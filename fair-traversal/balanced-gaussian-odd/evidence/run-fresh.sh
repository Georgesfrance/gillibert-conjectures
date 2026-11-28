#!/usr/bin/env bash
set -euo pipefail
# Requirements: Lean4.33.1 commit819816b2e0a3bf405af45ae5c7af2491d8f5bee6,
# Mathlib0df444a360eaa60ab8c11dca51a86af692955474 with compatible caches.
# LEAN_BIN is the pinned lean executable. MATHLIB_LEAN_PATH must contain
# only compatible external package/core cache paths, separated by colons.
# Example: LEAN_BIN=/path/to/lean MATHLIB_LEAN_PATH=/.../mathlib/...:/.../batteries/... bash run-fresh.sh
evidence_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
archive_dir=$(cd -- "$evidence_dir/.." && pwd)
build_dir=${1:-"$archive_dir/fresh-build"}
test ! -e "$build_dir" || { echo 'Choose a new build directory.' >&2; exit 1; }
: "${LEAN_BIN:?Set LEAN_BIN to the pinned Lean executable}"
: "${MATHLIB_LEAN_PATH:?Set external Mathlib/package/core paths}"
mkdir -p "$build_dir"
build_dir=$(cd -- "$build_dir" && pwd)
cp "$archive_dir"/lean/*.lean "$build_dir/"
cp "$evidence_dir/AuditType.lean" "$build_dir/"
"$LEAN_BIN" --version | tee "$build_dir/environment.log"
export LEAN_PATH="$build_dir:$MATHLIB_LEAN_PATH"
python3 - "$evidence_dir/source-manifest.json" "$build_dir" <<'PY'
import hashlib,json,pathlib,sys
m=json.loads(pathlib.Path(sys.argv[1]).read_text())
p=pathlib.Path(sys.argv[2])
for name,digest in m['source_sha256'].items():
    assert hashlib.sha256((p/name).read_bytes()).hexdigest()==digest,name
(p/'compile-order.txt').write_text('\n'.join(m['compile_order'])+'\n')
PY
cd "$build_dir"
while IFS= read -r module; do
  "$LEAN_BIN" -j1 -M12000 -o "$module.olean" "$module.lean" > "$module.log" 2>&1
  echo "Checked $module"
done < compile-order.txt
"$LEAN_BIN" -j1 -M12000 AuditType.lean > AuditType.log 2>&1
cat AuditType.log
