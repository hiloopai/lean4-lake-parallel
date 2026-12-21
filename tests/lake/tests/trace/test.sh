#!/usr/bin/env bash
source ../common.sh

./clean.sh

# ---
# Tests aspects of Lake tracing
# ---

# Tests that a build produces a trace
test_exp ! -f .lake/build/lib/lean/Foo.trace
test_out "Built Foo" build
test_exp -f .lake/build/lib/lean/Foo.trace

# Tests that a proper trace prevents a rebuild
test_run build --no-build

# A valid prefix must not hide trailing bytes in a hash file.
hash=.lake/build/lib/lean/Foo.olean.hash
cp "$hash" "$hash.expected"
printf '\377' >> "$hash"
test_run build --no-build --wfail
test_cmd cmp "$hash.expected" "$hash"

# Rehash even a well-formed sidecar when explicitly requested.
printf '0123456789abcdef' > "$hash"
test_run build --no-build --wfail --rehash
test_cmd cmp "$hash.expected" "$hash"
rm "$hash.expected"

# Tests that Lake accepts pure numerical traces
if command -v jq > /dev/null; then # skip if no jq found
  jq -r '.depHash' .lake/build/lib/lean/Foo.trace > .lake/build/lib/lean/Foo.trace.hash
  test_cmd cat .lake/build/lib/lean/Foo.trace.hash
  perl -le "print hex('$(cat .lake/build/lib/lean/Foo.trace.hash)')" > .lake/build/lib/lean/Foo.trace
  test_cmd cat .lake/build/lib/lean/Foo.trace
  test_run build --no-build
fi

# Tests that removal of the trace causes a rebuild without `--old`
test_cmd rm .lake/build/lib/lean/Foo.trace
test_run build --old --no-build
test_out "Built Foo" build
test_run build --no-build

# Tests that an invalid trace causes a rebuild without `--old`
echo > .lake/build/lib/lean/Foo.trace
test_run build --old --no-build
test_out "Built Foo" build
test_run build --no-build

# Cleanup
rm -f produced.out
