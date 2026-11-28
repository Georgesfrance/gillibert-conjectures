#!/usr/bin/env bash
set -euo pipefail
export PATH=/root/erdos-lean-20261126/lean-4.33.1-linux/bin:$PATH
cd /root/erdos-lean-20261126/formal-conjectures
task='/mnt/c/Projets C/gillibert/fair-traversal'
export LEAN_PATH="$task:$(lake env printenv LEAN_PATH)"
for module in FairEdgeDisjointUnion EdgeTransitiveHamiltonianFairness; do
  lean -j1 -M12000 --root="$task" "$task/$module.lean" > "$task/independent-root-$module-check.log" 2>&1
  cat "$task/independent-root-$module-check.log"
done
