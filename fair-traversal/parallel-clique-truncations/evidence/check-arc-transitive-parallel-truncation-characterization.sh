#!/bin/bash
set -euo pipefail
export PATH=/root/erdos-lean-20261126/lean-4.33.1-linux/bin:$PATH
cd /root/erdos-lean-20261126/formal-conjectures
export LEAN_PATH="/mnt/c/Projets C/gillibert/fair-traversal:$(lake env printenv LEAN_PATH)"
lean -j1 -M12000 -R '/mnt/c/Projets C/gillibert/fair-traversal' -o '/mnt/c/Projets C/gillibert/fair-traversal/ArcTransitiveParallelTruncationCharacterization.olean' '/mnt/c/Projets C/gillibert/fair-traversal/ArcTransitiveParallelTruncationCharacterization.lean' > '/mnt/c/Projets C/gillibert/fair-traversal/arc-transitive-parallel-truncation-characterization-check.log' 2>&1
cat '/mnt/c/Projets C/gillibert/fair-traversal/arc-transitive-parallel-truncation-characterization-check.log'
