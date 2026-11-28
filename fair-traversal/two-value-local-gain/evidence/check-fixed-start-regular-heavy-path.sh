#!/bin/bash
set -euo pipefail
export PATH=/root/erdos-lean-20261126/lean-4.33.1-linux/bin:$PATH
cd /root/erdos-lean-20261126/formal-conjectures
lake env lean -j1 -M3000 -R '/mnt/c/Projets C/gillibert/fair-traversal' -o '/mnt/c/Projets C/gillibert/fair-traversal/FixedStartRegularHeavyPath.olean' '/mnt/c/Projets C/gillibert/fair-traversal/FixedStartRegularHeavyPath.lean' > '/mnt/c/Projets C/gillibert/fair-traversal/fixed-start-regular-heavy-path-check.log' 2>&1
cat '/mnt/c/Projets C/gillibert/fair-traversal/fixed-start-regular-heavy-path-check.log'
