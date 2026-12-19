import Lake

/-! Test Lake artifact caching and output mapping visibility. -/

open System Lake DSL

package test where
  enableArtifactCache := true
  restoreAllArtifacts := get_config? restoreAll |>.bind envToBool?

lean_lib Test

lean_lib Module

lean_lib Ignored

lean_exe test where
  root := `Main

-- Parallel built-in writes must be visible to custom targets before the build ends.
target records pkg : Unit := do
  let jobs ← (Array.range 64).mapM fun i => Job.async <| withCurrPackage pkg do
    let some ref := (← getBuildContext).outputsRef? | error "expected -o"
    let key := Hash.ofNat (i + 1)
    let file := pkg.buildDir / s!"record-{i}"
    ref.insert key "old"
    setTrace (.ofHash key "record")
    let art ← buildArtifactUnlessUpToDate file (text := true) do
      createParentDirs file
      IO.FS.writeFile file (toString i)
    unless (← ref.get? key) == some (Lean.toJson art.descr) do
      error "missing or stale output"
  return Job.mixArray jobs
