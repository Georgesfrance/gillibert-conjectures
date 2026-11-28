#!/usr/bin/env bash
set -euo pipefail
export PATH=/root/erdos-lean-20261126/lean-4.33.1-linux/bin:$PATH
cd /root/erdos-lean-20261126/formal-conjectures
task='/mnt/c/Projets C/gillibert/fair-traversal'
export LEAN_PATH="$task:$(lake env printenv LEAN_PATH)"
lean -j1 -M4000 --root="$task" -o "$task/NonnegativeRationalDenominators.olean" "$task/NonnegativeRationalDenominators.lean" > "$task/nonnegative-rational-denominators-check.log" 2>&1
cat "$task/nonnegative-rational-denominators-check.log"
lean -j1 -M12000 --root="$task" -o "$task/RationalWeightedHamiltonianFamily.olean" "$task/RationalWeightedHamiltonianFamily.lean" > "$task/rational-weighted-hamiltonian-family-check.log" 2>&1
cat "$task/rational-weighted-hamiltonian-family-check.log"
