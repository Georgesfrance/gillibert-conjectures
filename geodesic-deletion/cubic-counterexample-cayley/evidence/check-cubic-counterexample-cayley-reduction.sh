#!/bin/bash
set -euo pipefail
export PATH=/root/erdos-lean-20261126/lean-4.33.1-linux/bin:$PATH
cd /root/erdos-lean-20261126/formal-conjectures
lake env bash -c 'export LEAN_PATH="/mnt/c/Projets C/gillibert/geodesic-deletion:$LEAN_PATH"; lean -j1 -M12000 --root="/mnt/c/Projets C/gillibert/geodesic-deletion" -o "/mnt/c/Projets C/gillibert/geodesic-deletion/CubicCounterexampleCayleyReduction.olean" "/mnt/c/Projets C/gillibert/geodesic-deletion/CubicCounterexampleCayleyReduction.lean"' > '/mnt/c/Projets C/gillibert/geodesic-deletion/CubicCounterexampleCayleyReduction-check.log' 2>&1
cat '/mnt/c/Projets C/gillibert/geodesic-deletion/CubicCounterexampleCayleyReduction-check.log'
