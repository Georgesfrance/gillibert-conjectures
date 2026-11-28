#!/usr/bin/env bash
set -euo pipefail
export PATH=/root/erdos-lean-20261126/lean-4.33.1-linux/bin:$PATH
cd /root/erdos-lean-20261126/formal-conjectures
task='/mnt/c/Projets C/gillibert/fair-traversal'
export LEAN_PATH="$task:$(lake env printenv LEAN_PATH)"
modules=(FiniteNaturalWeightedCriterion RationalHamiltonianIncidence FairNaturalWeightedCriterion FairNaturalIntegerCriterion)
if (( $# )); then modules=("$@"); fi
for module in "${modules[@]}"; do
  lean -j1 -M12000 --root="$task" -o "$task/$module.olean" "$task/$module.lean" > "$task/natural-criterion-$module-check.log" 2>&1
  cat "$task/natural-criterion-$module-check.log"
done
