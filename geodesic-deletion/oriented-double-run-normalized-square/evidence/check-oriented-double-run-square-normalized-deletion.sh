#!/usr/bin/env bash
set -euo pipefail
export PATH=/root/erdos-lean-20261126/lean-4.33.1-linux/bin:$PATH
cd /root/erdos-lean-20261126/formal-conjectures
task='/mnt/c/Projets C/gillibert/geodesic-deletion'
free -m
lake env bash -c 'export LEAN_PATH="/mnt/c/Projets C/gillibert/geodesic-deletion:$LEAN_PATH"; lean -j1 -M12000 --root="/mnt/c/Projets C/gillibert/geodesic-deletion" -o "/mnt/c/Projets C/gillibert/geodesic-deletion/OrientedDoubleRunSquareNormalizedDeletion.olean" "/mnt/c/Projets C/gillibert/geodesic-deletion/OrientedDoubleRunSquareNormalizedDeletion.lean"' > "$task/oriented-double-run-square-normalized-deletion-check.log" 2>&1
cat "$task/oriented-double-run-square-normalized-deletion-check.log"
