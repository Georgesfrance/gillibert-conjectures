#!/usr/bin/env bash
set -euo pipefail
export PATH=/root/erdos-lean-20261126/lean-4.33.1-linux/bin:$PATH
cd /root/erdos-lean-20261126/formal-conjectures
task='/mnt/c/Projets C/gillibert/geodesic-deletion'
export LEAN_PATH="$task:$(lake env printenv LEAN_PATH)"
lean -j1 -M6000 --root="$task" "$task/WeightedC22Counterexample.lean" > "$task/weighted-c22-independent-root-check.log" 2>&1
cat "$task/weighted-c22-independent-root-check.log"
