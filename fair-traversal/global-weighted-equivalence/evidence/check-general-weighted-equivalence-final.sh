#!/usr/bin/env bash
set -euo pipefail
export PATH=/root/erdos-lean-20261126/lean-4.33.1-linux/bin:$PATH
cd /root/erdos-lean-20261126/formal-conjectures
task='/mnt/c/Projets C/gillibert/fair-traversal'
export LEAN_PATH="$task:$(lake env printenv LEAN_PATH)"
lean -j1 -M12000 --root="$task" -o "$task/FairWeightedNecessity.olean" "$task/FairWeightedNecessity.lean" > "$task/fair-weighted-necessity-check.log" 2>&1
cat "$task/fair-weighted-necessity-check.log"
lean -j1 -M12000 --root="$task" -o "$task/FairUniformWeightedEquivalence.olean" "$task/FairUniformWeightedEquivalence.lean" > "$task/fair-uniform-weighted-equivalence-check.log" 2>&1
cat "$task/fair-uniform-weighted-equivalence-check.log"
