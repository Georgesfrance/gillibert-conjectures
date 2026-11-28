#!/bin/bash
set -euo pipefail
export PATH=/root/erdos-lean-20261126/lean-4.33.1-linux/bin:$PATH
cd /root/erdos-lean-20261126/formal-conjectures
task='/mnt/c/Projets C/gillibert/fair-traversal'
lake env lean -j1 -M3000 -R "$task" "$task/FixedStartRegularHeavyPath.lean" > "$task/independent-fixed-start-regular-heavy-path-check.log" 2>&1
cat "$task/independent-fixed-start-regular-heavy-path-check.log"
sha256sum "$task/FixedStartRegularHeavyPath.lean"
