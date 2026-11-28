#!/usr/bin/env bash
set -euo pipefail
export PATH=/root/erdos-lean-20261126/lean-4.33.1-linux/bin:$PATH
cd /root/erdos-lean-20261126/formal-conjectures
task='/mnt/c/Projets C/gillibert/fair-traversal/isolated-even-gp-audit'
export LEAN_PATH="$task:$(lake env printenv LEAN_PATH)"
lean -j1 -M12000 --root="$task" -o "$task/FairEvenGPSquareFairness.olean" "$task/FairEvenGPSquareFairness.lean" > "$task/FairEvenGPSquareFairness.log" 2>&1
lean -j1 -M12000 --root="$task" "$task/AuditSquareType.lean" > "$task/AuditSquareType.log" 2>&1
cat "$task/AuditSquareType.log"
printf 'ISOLATED_SQUARE_EXTENSION_EXIT0\n' > "$task/square-build.marker"
