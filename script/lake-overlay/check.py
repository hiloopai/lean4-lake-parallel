"""Select, test and check the Lake overlay against the release toolchain it overlays.

  check.py select PREFIX BUILD OUT        copy the built Lake files that differ from PREFIX's into OUT
  check.py tests RELEASE OVERLAY LOGS     check overlay features and compare tests/lake exit codes
  check.py sound RELEASE OVERLAY WORK LOGS
      the same edits built by both toolchains' Lake in copies of WORK (as `build.sh` left it):
      exit codes, job counts, built modules and every trace must match. A stock-vs-stock
      control must match too, or the check itself is broken.
"""

import concurrent.futures
import fcntl
import filecmp
import hashlib
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
from contextlib import contextmanager
from pathlib import Path
from select import POLLIN, poll

REPO = Path(__file__).resolve().parents[2]
# Every file a toolchain carries for Lake. Lake's own build also writes traces and hashes there.
LAKE_LIB = re.compile(r"lib/lean/(?:Lake(?:Main)?|Lake/.+)\.(?:olean|olean\.private|olean\.server|ilean|ir|ir\.sig)")
LAKE_BIN = {"bin/lake", "lib/lean/libLake.a", "lib/lean/libLake_shared.so"}
SKIP_TESTS = re.compile(r"lake-packages|bootstrap|toolchain|online")


def lake_files(root: Path) -> set[str]:
    found = set()
    for path in (root / "lib/lean").rglob("*"):
        rel = path.relative_to(root).as_posix()
        if path.is_file() and (LAKE_LIB.fullmatch(rel) or rel in LAKE_BIN):
            found.add(rel)
    if (root / "bin/lake").is_file():
        found.add("bin/lake")
    return found


def select(prefix: Path, build: Path, out: Path) -> None:
    release, built = lake_files(prefix), lake_files(build)
    if release - built or built - release:
        sys.exit(f"file sets differ: missing {sorted(release - built)[:20]}, extra {sorted(built - release)[:20]}")
    changed = {rel: build / rel for rel in release if not filecmp.cmp(prefix / rel, build / rel, shallow=False)}
    # The toolchain also ships Lake's sources, which its `.ilean` files point into.
    sources = REPO / "src/lake"
    shipped = {p.relative_to(prefix / "src/lean/lake").as_posix() for p in (prefix / "src/lean/lake").rglob("*.lean")}
    ours = {p.relative_to(sources).as_posix() for p in sources.rglob("*.lean")}
    if shipped != ours:
        sys.exit(f"Lake sources differ in name: {sorted(shipped ^ ours)[:20]}")
    for rel in sorted(ours):
        if not filecmp.cmp(prefix / "src/lean/lake" / rel, sources / rel, shallow=False):
            changed[f"src/lean/lake/{rel}"] = sources / rel
    for rel, source in changed.items():
        (out / rel).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(source, out / rel)
    size = sum((out / rel).stat().st_size for rel in changed)
    print(f"{len(changed)} Lake files differ from the release ({size} bytes)")
    print("\n".join(sorted(changed)))


def toolchain_env(prefix: Path, home: Path) -> dict[str, str]:
    home.mkdir(parents=True, exist_ok=True)
    return dict(
        os.environ,
        PATH=f"{prefix}/bin:{os.environ['PATH']}",
        LAKE=str(prefix / "bin/lake"),
        HOME=str(home),
        XDG_CACHE_HOME=str(home / ".cache"),
        ELAN="false",
        LAKE_ARTIFACT_CACHE="false",
        GIT_AUTHOR_NAME="test",
        GIT_AUTHOR_EMAIL="test@example.invalid",
        GIT_COMMITTER_NAME="test",
        GIT_COMMITTER_EMAIL="test@example.invalid",
    )


def compiler_slots(overlay: Path) -> None:
    """Gate real module compilers during elaboration to observe the first wave."""
    with tempfile.TemporaryDirectory() as tmp:
        env = toolchain_env(overlay, Path(tmp) / "home")
        env.pop("LAKE_LEAN_JOBS", None)
        env.pop("LAKE_LEAN_GROUP_JOBS", None)
        env.update(LEAN_NUM_THREADS="32", LAKE_ARTIFACT_CACHE="true",
                   LAKE_RESTORE_ARTIFACTS="true", LAKE_OUTPUTS_UNPACKED="1")
        cmd = ["lake", "build", "--wfail", "-o", "outputs.jsonl", "+Test"]
        for bad in ("", "0", "-1", "abc"):
            p = subprocess.run(["lake", "--version"], env=dict(env, LAKE_LEAN_JOBS=bad), capture_output=True)
            assert p.returncode and b"invalid LAKE_LEAN_JOBS" in p.stderr, bad
        for bad in ("", "0:A:B", "-1:A:B", "1:A", "1::B", "1:A.:B", "1:A:", "1:A:B.C", "1:A:*"):
            p = subprocess.run(["lake", "--version"], env=dict(env, LAKE_LEAN_GROUP_JOBS=bad), capture_output=True)
            assert p.returncode and b"invalid LAKE_LEAN_GROUP_JOBS" in p.stderr, bad

        # Two group members, a similar component, and a similar namespace.
        modules = ["Test.A.Hot", "Test.A.X.Hot.Part", "Test.A.Hotter", "Test.AB.Hot"]
        files = [Path(m.replace(".", "/") + ".lean") for m in modules]
        group = "1:Test.A:Hot"

        @contextmanager
        def build(name: str, limit: int | None, grouped: bool = False):
            root = Path(tmp) / name
            (root / "Test").mkdir(parents=True)
            # Lean starts workers lazily. Nest four tasks so each needs a worker
            # before any compiler can block one waiting for the gate.
            (root / "lakefile.lean").write_text(
                'import Lake.DSL\nopen Lake DSL\npackage test\nlean_lib Test\n'
                'private def startWorkers : Nat → IO Unit\n'
                '  | 0 => pure ()\n'
                '  | n+1 => do IO.ofExcept (← IO.asTask (startWorkers n)).get\n'
                '#eval startWorkers 4\n'
            )
            imports = ""
            for i, file in enumerate(files):
                imports += f"import {modules[i]}\n"
                (root / file).parent.mkdir(exist_ok=True, parents=True)
                (root / file).write_text(
                    'module\n/-! Report entry before waiting for the build gate. -/\n'
                    f'#eval do\n  IO.FS.writeFile "ready" "{i}"\n'
                    '  IO.FS.withFile "gate" .read fun h => h.lock false\n'
                    f'public def n{i} := {i}\n'
                )
            (root / "Test.lean").write_text(
                imports + "/-! Require all four leaves. -/\nexample : n0 + n1 + n2 + n3 = 6 := rfl\n"
            )
            settings = dict(env, LAKE_CACHE_DIR=str(root / "cache"))
            if limit is not None:
                settings["LAKE_LEAN_JOBS"] = str(limit)
            if grouped:
                settings["LAKE_LEAN_GROUP_JOBS"] = group
            wave = min(limit or 4, 3 if grouped else 4)
            os.mkfifo(root / "ready")
            with open(root / "ready", "r+b", buffering=0) as ready, open(root / "gate", "w") as gate:
                fcntl.flock(gate, fcntl.LOCK_EX)
                events = poll()
                events.register(ready, POLLIN)
                with subprocess.Popen(cmd, cwd=root, env=settings, start_new_session=True) as p:
                    try:
                        signals = set()
                        for received in range(wave):
                            if not events.poll(30000):
                                prepared = sorted(f.name for f in root.rglob("*.setup.json"))
                                raise AssertionError(
                                    f"{name}: got {received}/{wave} compiler signals, "
                                    f"Lake exit={p.poll()}, setup files={prepared}"
                                )
                            signals.add(int(ready.read(1)))
                        assert len(signals) == wave and signals <= set(range(4)), signals
                        if grouped:
                            assert len(signals & {0, 1}) <= 1, signals
                        if wave < 4 and events.poll(300):
                            raise AssertionError(f"{name}: more than {wave} compilers")
                        yield p
                        fcntl.flock(gate, fcntl.LOCK_UN)
                        code = p.wait(timeout=60)
                        assert code == (-signal.SIGKILL if name == "cancel" else 0), (name, code)
                    finally:
                        if p.poll() is None:
                            os.killpg(p.pid, signal.SIGKILL)

        with build("default", None):
            pass
        with build("many", 2), build("cancel", 1, grouped=True) as p:
            os.killpg(p.pid, signal.SIGKILL)
        with build("one", 1):
            pass

        with build("grouped", 3, grouped=True):
            pass
        with build("group-only", None, grouped=True):
            pass

        # Every failing sibling must release its slot for the next.
        root = Path(tmp) / "cancel"
        default = Path(tmp) / "default"
        settings = dict(env, LAKE_LEAN_JOBS="1", LAKE_LEAN_GROUP_JOBS=group, LAKE_CACHE_DIR=str(default / "cache"))
        for i, file in enumerate(files):
            (root / file).write_text(f"/-! Fail this sibling. -/\n#check missing{i}\n")
        failed = subprocess.run(cmd, cwd=root, env=settings, capture_output=True, text=True, timeout=60)
        assert failed.returncode and all(f"missing{i}" in failed.stdout + failed.stderr for i in range(4))
        shutil.copytree(default / "Test", root / "Test", dirs_exist_ok=True)
        subprocess.run([*cmd, "--no-build"], cwd=root, env=settings, check=True, timeout=60)

        def outputs(name):
            header, *entries = (Path(tmp) / name / "outputs.jsonl").read_text().splitlines()
            records = dict(map(json.loads, entries))
            assert len(records) == 5 and all(isinstance(v, dict) and "o" in v for v in records.values())
            return header, records

        for name in ("many", "one", "cancel", "grouped", "group-only"):
            assert outputs(name) == outputs("default"), name


def warning_outputs(overlay: Path) -> None:
    """Do not export a compiler warning as a log-free module cache hit."""
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        env = toolchain_env(overlay, root / "home")
        cache = root / "cache"
        env.update(LAKE_CACHE_DIR=str(cache), LAKE_ARTIFACT_CACHE="true",
                   LAKE_RESTORE_ARTIFACTS="true", LAKE_OUTPUTS_UNPACKED="1")
        (root / "lakefile.toml").write_text('name="test"\n[[lean_lib]]\nname="Test"\n')
        (root / "Test").mkdir()
        (root / "Test/Good.lean").write_text("module\n/-! Clean dependency. -/\npublic def val := 1\n")
        (root / "Test.lean").write_text(
            "module\npublic import Test.Good\n/-! Emit an unused variable warning. -/\n"
            "set_option linter.unusedVariables true\npublic def f (x : Nat) : Nat := val\n"
        )
        build = root / ".lake/build"

        def check(*flags, code):
            p = subprocess.run(["lake", "build", *flags, "-o", "map", "+Test"],
                               cwd=root, env=env, timeout=60, capture_output=True, text=True)
            log = p.stdout + p.stderr
            assert p.returncode == code, (flags, log)
            assert "warning:" in log and "linter.unusedVariables" in log, log
            key = json.loads((build / "lib/lean/Test.trace").read_text())["depHash"]
            assert not (cache / "outputs/test" / f"{key}.json").exists()
            rows = dict(map(json.loads, (root / "map").read_text().splitlines()[1:]))
            good = json.loads((build / "lib/lean/Test/Good.trace").read_text())["depHash"]
            assert set(rows) == {good}
            return rows

        outputs = check(code=0)
        assert check("--wfail", "--no-build", code=1) == outputs
        build.rename(root / "previous")
        subprocess.run(["lake", "build", "--wfail", "--no-build", "+Test.Good"],
                       cwd=root, env=env, timeout=60, check=True)
        assert check("--wfail", code=1) == outputs


def single_archive(overlay: Path) -> None:
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        env = dict(toolchain_env(overlay, root / "home"), RAYON_NUM_THREADS="4")
        for file in ("lakefile.toml", "Test.lean"):
            shutil.copyfile(REPO / "tests/lake/tests/ltar" / file, root / file)

        def build(*args):
            return subprocess.check_output(
                ["lake", "build", "-v", "--wfail", *args], cwd=root, env=env,
                stderr=subprocess.STDOUT, text=True, timeout=60,
            )

        packed = build("+Test:ltar")
        assert "RAYON_NUM_THREADS=1 " not in packed, packed
        olean = root / ".lake/build/lib/lean/Test.olean"
        original = olean.read_bytes()
        olean.unlink()
        log = build("--no-build", "+Test")
        unpack, = (line for line in log.splitlines() if " -x -j -" in line)
        assert "RAYON_NUM_THREADS=1 " in unpack and " --jobs" not in unpack, unpack
        assert olean.read_bytes() == original


def tests(release: Path, overlay: Path, logs: Path) -> None:
    compiler_slots(overlay)
    warning_outputs(overlay)
    single_archive(overlay)
    lake_tests = REPO / "tests/lake"
    names = sorted(
        p.parent.relative_to(lake_tests).as_posix()
        for group in ("tests", "examples")
        for p in (lake_tests / group).glob("*/test.sh")
        if not SKIP_TESTS.search(p.parent.name)
    )
    scratch = Path(tempfile.mkdtemp(prefix="lake-tests-"))
    roots = {}
    for variant, prefix in (("release", release), ("overlay", overlay)):
        root = scratch / variant
        shutil.copytree(REPO / "tests/lake", root / "tests/lake", symlinks=True)
        shutil.copytree(REPO / "src/lake", root / "src/lake", symlinks=True)
        # All run_test.sh workers enter this workspace via lake env. Finish
        # writing its initial manifest before any other process can read it.
        subprocess.run(
            ["lake", "env", "true"], cwd=root / "tests/lake",
            env=toolchain_env(prefix, scratch / "home" / variant), check=True,
        )
        roots[variant] = root

    def run(variant: str, name: str) -> tuple[str, str, int]:
        prefix = release if variant == "release" else overlay
        env = toolchain_env(prefix, scratch / "home" / variant / name.replace("/", "-"))
        if name == "tests/cache":
            # Stock Lake diagnoses a missing key before checking for a missing value.
            env["LAKE_TEST_EMPTY_ROW_BOUND"] = "0" if variant == "release" else "1"
        with open(logs / f"test-{variant}-{name.replace('/', '-')}.log", "wb") as log:
            code = subprocess.run(
                ["timeout", "900", "bash", "run_test.sh", name],
                cwd=roots[variant] / "tests/lake", env=env, stdout=log, stderr=subprocess.STDOUT,
            ).returncode
        return variant, name, code

    def both(name: str) -> tuple[str, dict[str, int]]:
        # One toolchain after the other: some tests bind fixed ports.
        return name, {variant: run(variant, name)[2] for variant in roots}

    with concurrent.futures.ThreadPoolExecutor(max_workers=os.cpu_count() or 2) as pool:
        codes = dict(pool.map(both, names))
    mismatch = {name: c for name, c in codes.items() if c["release"] != c["overlay"]}
    failing = sorted(name for name, c in codes.items() if c["release"] != 0)
    (logs / "tests.json").write_text(json.dumps({"codes": codes, "mismatch": mismatch}, indent=1))
    print(f"{len(names)} tests; failing under both toolchains: {failing}")
    if mismatch:
        sys.exit(f"exit codes differ: {mismatch}")


M1 = "src/lake/Lake/Load/Resolve.lean"
M2 = "src/lake/Lake/Load/Lean/Eval.lean"
STEPS = [
    ("noop", None),
    ("private-theorem", (M1, "\nprivate theorem lakeOverlayEdit1 : (1 : Nat) + 1 = 2 := rfl\n")),
    ("public-theorem", (M2, "\npublic theorem lakeOverlayEdit2 : (2 : Nat) + 2 = 4 := rfl\n")),
    ("changed-statement", (M2, "\npublic theorem lakeOverlayEdit2 : (2 : Nat) + 3 = 5 := rfl\n")),
    ("revert", None),
]


def strip_times(value):
    if isinstance(value, dict):
        return {k: strip_times(v) for k, v in value.items() if "time" not in k.lower()}
    if isinstance(value, list):
        return [strip_times(v) for v in value]
    return value


def traces(tree: Path, paths: dict[str, str]) -> dict[str, str]:
    """Each trace's hash, with `paths` (longest first) replaced and timings dropped."""
    out = {}
    for path in (tree / "pkg/.lake").rglob("*.trace"):
        data = path.read_bytes()
        for old in sorted(paths, key=len, reverse=True):
            data = data.replace(old.encode(), paths[old].encode())
        try:
            data = json.dumps(strip_times(json.loads(data)), sort_keys=True).encode()
        except ValueError:
            pass
        out[path.relative_to(tree).as_posix()] = hashlib.sha256(data).hexdigest()
    return out


def sound(release: Path, overlay: Path, work: Path, logs: Path) -> None:
    trees = {"stock": work, "control": work.with_name(f"{work.name}-control"), "overlay": work.with_name(f"{work.name}-overlay")}
    for name in ("control", "overlay"):
        shutil.copytree(work, trees[name], symlinks=True)
    # Copies keep traces that name the tree they were built in, and toolchain paths differ.
    paths = {str(t): "<TREE>" for t in trees.values()} | {str(release): "<LEAN>", str(overlay): "<LEAN>"}
    original = {f: (work / f).read_text() for f in (M1, M2)}
    results: dict[str, list[dict]] = {}
    for name, tree in trees.items():
        prefix = overlay if name == "overlay" else release
        env = toolchain_env(prefix, tree.with_name(f"{tree.name}-home"))
        rows = []
        for step, edit in STEPS:
            if edit:
                (tree / edit[0]).write_text(original[edit[0]] + edit[1])
            if step == "revert":
                for f, text in original.items():
                    (tree / f).write_text(text)
            p = subprocess.run(["lake", "build"], cwd=tree / "pkg", env=env, capture_output=True, text=True)
            output = p.stdout + p.stderr
            (logs / f"sound-{name}-{step}.log").write_text(output)
            jobs = re.findall(r"\((\d+) jobs\)", output)
            rows.append({
                "step": step, "exit": p.returncode, "jobs": jobs[-1] if jobs else None,
                "built": sorted(set(re.findall(r"\] (?:Built|Building|Replayed|Unpacked|Fetched) (\S+)", output))),
                "traces": traces(tree, paths),
            })
            print(json.dumps({"tree": name, "step": step, "exit": p.returncode, "jobs": rows[-1]["jobs"],
                              "built": len(rows[-1]["built"]), "traces": len(rows[-1]["traces"])}), flush=True)
        results[name] = rows
    stock = {row["step"]: row for row in results["stock"]}
    if stock["noop"]["built"] or not stock["public-theorem"]["built"]:
        sys.exit("the edits did not exercise the build")
    summary, failed = [], False
    for other in ("control", "overlay"):
        for a, b in zip(results["stock"], results[other]):
            diff = sorted(k for k in a["traces"].keys() | b["traces"].keys() if a["traces"].get(k) != b["traces"].get(k))
            row = {"pair": f"stock-{other}", "step": a["step"], "exit": [a["exit"], b["exit"]],
                   "jobs": [a["jobs"], b["jobs"]], "built": len(a["built"]), "built_equal": a["built"] == b["built"],
                   "traces": len(a["traces"]), "trace_diffs": diff[:20]}
            failed |= a["exit"] != b["exit"] or a["jobs"] != b["jobs"] or not row["built_equal"] or bool(diff)
            summary.append(row)
            print(json.dumps(row))
    (logs / "sound.json").write_text(json.dumps(summary, indent=1))
    if failed:
        sys.exit("stock and overlay builds differ")


if __name__ == "__main__":
    command, *args = sys.argv[1:]
    {"select": select, "tests": tests, "sound": sound}[command](*map(Path, args))
