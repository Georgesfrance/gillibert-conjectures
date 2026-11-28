#!/bin/bash
set -euo pipefail
export PATH=/root/erdos-lean-20261126/lean-4.33.1-linux/bin:$PATH
cd /root/erdos-lean-20261126/formal-conjectures
task='/mnt/c/Projets C/gillibert/fair-traversal'
lake env bash -c 'export LEAN_PATH="/mnt/c/Projets C/gillibert/fair-traversal:$LEAN_PATH"; lean -j1 -M4000 --root="/mnt/c/Projets C/gillibert/fair-traversal" "/mnt/c/Projets C/gillibert/fair-traversal/RegularLayerSeedExtension.lean"' > "$task/independent-regular-layer-seed-extension-check.log" 2>&1
cat "$task/independent-regular-layer-seed-extension-check.log"
sha256sum "$task/RegularLayerSeedExtension.lean"
lake env bash -c 'export LEAN_PATH="/mnt/c/Projets C/gillibert/fair-traversal:$LEAN_PATH"; lean -j1 -M4000 --root="/mnt/c/Projets C/gillibert/fair-traversal" "/mnt/c/Projets C/gillibert/fair-traversal/RegularLayerSeedLifting.lean"' > "$task/independent-regular-layer-seed-lifting-check.log" 2>&1
cat "$task/independent-regular-layer-seed-lifting-check.log"
sha256sum "$task/RegularLayerSeedLifting.lean"
