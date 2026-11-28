#!/usr/bin/env bash
set -euo pipefail
export PATH=/root/erdos-lean-20261126/lean-4.33.1-linux/bin:$PATH
cd /root/erdos-lean-20261126/formal-conjectures
task='/mnt/c/Projets C/gillibert/geodesic-deletion'
export LEAN_PATH="$task:$(lake env printenv LEAN_PATH)"
modules=(OneThreeDoubleRunSquareReduction OneThreeDoubleRunGeodesicDeletion TwoMatchingHexagonFinitePatterns TwoMatchingHexagonWordRelations ActualOrientedHexagonLetters TwoMatchingActualHexagonDeletion)
for module in "${modules[@]}"; do
  sha256sum "$task/$module.lean"
  lean -j1 -M12000 --root="$task" "$task/$module.lean" > "$task/independent-$module-check.log" 2>&1
  cat "$task/independent-$module-check.log"
done
