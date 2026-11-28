#!/usr/bin/env bash
set -euo pipefail
export PATH=/root/erdos-lean-20261126/lean-4.33.1-linux/bin:$PATH
cd /root/erdos-lean-20261126/formal-conjectures
task='/mnt/c/Projets C/gillibert/fair-traversal'
export LEAN_PATH="$task:$(lake env printenv LEAN_PATH)"
lean -j1 -M6000 --root="$task" -o "$task/FiniteRationalStrictSeparator.olean" "$task/FiniteRationalStrictSeparator.lean" > "$task/finite-rational-strict-separator-check.log" 2>&1
cat "$task/finite-rational-strict-separator-check.log"
