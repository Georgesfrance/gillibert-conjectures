#!/bin/bash
set -euo pipefail
export PATH=/root/erdos-lean-20261126/lean-4.33.1-linux/bin:$PATH
cd /root/erdos-lean-20261126/formal-conjectures
task='/mnt/c/Projets C/gillibert/fair-traversal'
lake env bash -c 'export LEAN_PATH="/mnt/c/Projets C/gillibert/fair-traversal:$LEAN_PATH"; lean -j1 -M4000 -R "/mnt/c/Projets C/gillibert/fair-traversal" "/mnt/c/Projets C/gillibert/fair-traversal/TwoValueWeightedFreeGain.lean"' > "$task/independent-two-value-weighted-free-gain-check.log" 2>&1
cat "$task/independent-two-value-weighted-free-gain-check.log"
sha256sum "$task/TwoValueWeightedFreeGain.lean"
