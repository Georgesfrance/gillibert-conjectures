#!/usr/bin/env bash
set -euo pipefail
export PATH=/root/erdos-lean-20261126/lean-4.33.1-linux/bin:$PATH
cd /root/erdos-lean-20261126/formal-conjectures
task='/mnt/c/Projets C/gillibert/geodesic-deletion'
lake env bash -c 'export LEAN_PATH="/mnt/c/Projets C/gillibert/geodesic-deletion:$LEAN_PATH"; lean -j1 -M6000 --root="/mnt/c/Projets C/gillibert/geodesic-deletion" -o "/mnt/c/Projets C/gillibert/geodesic-deletion/WeightedC22Counterexample.olean" "/mnt/c/Projets C/gillibert/geodesic-deletion/WeightedC22Counterexample.lean"' > "$task/weighted-c22-counterexample-check.log" 2>&1
cat "$task/weighted-c22-counterexample-check.log"
