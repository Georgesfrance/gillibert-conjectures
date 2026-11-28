#!/usr/bin/env bash
set -euo pipefail
export PATH=/root/erdos-lean-20261126/lean-4.33.1-linux/bin:$PATH
cd /root/erdos-lean-20261126/formal-conjectures
task='/mnt/c/Projets C/gillibert/geodesic-deletion'
export LEAN_PATH="$task:$(lake env printenv LEAN_PATH)"
lean -j1 -M12000 --root="$task" "$task/HaarAbelianGeodesicDeletion.lean" > "$task/haar-abelian-geodesic-deletion-independent-check.log" 2>&1
cat "$task/haar-abelian-geodesic-deletion-independent-check.log"
lean -j1 -M12000 --root="$task" "$task/HaarAbelianAllGirthDeletion.lean" > "$task/haar-abelian-all-girth-deletion-independent-check.log" 2>&1
cat "$task/haar-abelian-all-girth-deletion-independent-check.log"
