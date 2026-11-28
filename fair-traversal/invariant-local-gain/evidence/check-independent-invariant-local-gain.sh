#!/bin/bash
set -euo pipefail
export PATH=/root/erdos-lean-20261126/lean-4.33.1-linux/bin:$PATH
cd /root/erdos-lean-20261126/formal-conjectures
task='/mnt/c/Projets C/gillibert/fair-traversal'
export LEAN_PATH="$task:$(lake env printenv LEAN_PATH)"
for module in InvariantThresholdRegularity RegularLayerChain RegularLayerWeightedGain FiniteWeightLevels IntrinsicInvariantFreeGain; do
  case "$module" in
    InvariantThresholdRegularity) stem=invariant-threshold-regularity ;;
    RegularLayerChain) stem=regular-layer-chain ;;
    RegularLayerWeightedGain) stem=regular-layer-weighted-gain ;;
    FiniteWeightLevels) stem=finite-weight-levels ;;
    IntrinsicInvariantFreeGain) stem=intrinsic-invariant-free-gain ;;
  esac
  lean -j1 -M4000 --root="$task" "$task/$module.lean" > "$task/independent-$stem-check.log" 2>&1
  cat "$task/independent-$stem-check.log"
  sha256sum "$task/$module.lean"
done
