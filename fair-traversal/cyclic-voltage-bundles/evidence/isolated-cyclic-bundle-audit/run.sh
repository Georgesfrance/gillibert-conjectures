#!/usr/bin/env bash
set -euo pipefail
export PATH=/root/erdos-lean-20261126/lean-4.33.1-linux/bin:$PATH
cd /root/erdos-lean-20261126/formal-conjectures
task='/mnt/c/Projets C/gillibert/fair-traversal/isolated-cyclic-bundle-audit'
export LEAN_PATH="$task:$(lake env printenv LEAN_PATH)"
lean --version > "$task/environment.log"
git -C .lake/packages/mathlib rev-parse HEAD >> "$task/environment.log"
if lean -j1 -M12000 --root="$task" -o "$task/FairCyclicVoltageGraph.olean" "$task/FairCyclicVoltageGraph.lean" > "$task/FairCyclicVoltageGraph.log" 2>&1; then
  printf 'Verified %s\n' 'FairCyclicVoltageGraph'
else
  cat "$task/FairCyclicVoltageGraph.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairCyclicVoltagePathChart.olean" "$task/FairCyclicVoltagePathChart.lean" > "$task/FairCyclicVoltagePathChart.log" 2>&1; then
  printf 'Verified %s\n' 'FairCyclicVoltagePathChart'
else
  cat "$task/FairCyclicVoltagePathChart.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairCyclicVoltageOrders.olean" "$task/FairCyclicVoltageOrders.lean" > "$task/FairCyclicVoltageOrders.log" 2>&1; then
  printf 'Verified %s\n' 'FairCyclicVoltageOrders'
else
  cat "$task/FairCyclicVoltageOrders.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairCyclicVoltageResidueStep.olean" "$task/FairCyclicVoltageResidueStep.lean" > "$task/FairCyclicVoltageResidueStep.log" 2>&1; then
  printf 'Verified %s\n' 'FairCyclicVoltageResidueStep'
else
  cat "$task/FairCyclicVoltageResidueStep.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairCyclicVoltageIndexStep.olean" "$task/FairCyclicVoltageIndexStep.lean" > "$task/FairCyclicVoltageIndexStep.log" 2>&1; then
  printf 'Verified %s\n' 'FairCyclicVoltageIndexStep'
else
  cat "$task/FairCyclicVoltageIndexStep.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairCyclicVoltageEnumerationWalk.olean" "$task/FairCyclicVoltageEnumerationWalk.lean" > "$task/FairCyclicVoltageEnumerationWalk.log" 2>&1; then
  printf 'Verified %s\n' 'FairCyclicVoltageEnumerationWalk'
else
  cat "$task/FairCyclicVoltageEnumerationWalk.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairCyclicVoltageLowLift.olean" "$task/FairCyclicVoltageLowLift.lean" > "$task/FairCyclicVoltageLowLift.log" 2>&1; then
  printf 'Verified %s\n' 'FairCyclicVoltageLowLift'
else
  cat "$task/FairCyclicVoltageLowLift.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairCyclicVoltageEnumerationEdges.olean" "$task/FairCyclicVoltageEnumerationEdges.lean" > "$task/FairCyclicVoltageEnumerationEdges.log" 2>&1; then
  printf 'Verified %s\n' 'FairCyclicVoltageEnumerationEdges'
else
  cat "$task/FairCyclicVoltageEnumerationEdges.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairCyclicVoltageEnumerationCounts.olean" "$task/FairCyclicVoltageEnumerationCounts.lean" > "$task/FairCyclicVoltageEnumerationCounts.log" 2>&1; then
  printf 'Verified %s\n' 'FairCyclicVoltageEnumerationCounts'
else
  cat "$task/FairCyclicVoltageEnumerationCounts.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairCyclicVoltageLowCounts.olean" "$task/FairCyclicVoltageLowCounts.lean" > "$task/FairCyclicVoltageLowCounts.log" 2>&1; then
  printf 'Verified %s\n' 'FairCyclicVoltageLowCounts'
else
  cat "$task/FairCyclicVoltageLowCounts.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairCyclicVoltageHighLift.olean" "$task/FairCyclicVoltageHighLift.lean" > "$task/FairCyclicVoltageHighLift.log" 2>&1; then
  printf 'Verified %s\n' 'FairCyclicVoltageHighLift'
else
  cat "$task/FairCyclicVoltageHighLift.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairCyclicVoltageDeckRotation.olean" "$task/FairCyclicVoltageDeckRotation.lean" > "$task/FairCyclicVoltageDeckRotation.log" 2>&1; then
  printf 'Verified %s\n' 'FairCyclicVoltageDeckRotation'
else
  cat "$task/FairCyclicVoltageDeckRotation.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairCyclicVoltageEdgeClasses.olean" "$task/FairCyclicVoltageEdgeClasses.lean" > "$task/FairCyclicVoltageEdgeClasses.log" 2>&1; then
  printf 'Verified %s\n' 'FairCyclicVoltageEdgeClasses'
else
  cat "$task/FairCyclicVoltageEdgeClasses.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairCyclicVoltageEdgeClassAction.olean" "$task/FairCyclicVoltageEdgeClassAction.lean" > "$task/FairCyclicVoltageEdgeClassAction.log" 2>&1; then
  printf 'Verified %s\n' 'FairCyclicVoltageEdgeClassAction'
else
  cat "$task/FairCyclicVoltageEdgeClassAction.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/AutEdgeAction.olean" "$task/AutEdgeAction.lean" > "$task/AutEdgeAction.log" 2>&1; then
  printf 'Verified %s\n' 'AutEdgeAction'
else
  cat "$task/AutEdgeAction.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/Symmetrization.olean" "$task/Symmetrization.lean" > "$task/Symmetrization.log" 2>&1; then
  printf 'Verified %s\n' 'Symmetrization'
else
  cat "$task/Symmetrization.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/TwoOrbitFairness.olean" "$task/TwoOrbitFairness.lean" > "$task/TwoOrbitFairness.log" 2>&1; then
  printf 'Verified %s\n' 'TwoOrbitFairness'
else
  cat "$task/TwoOrbitFairness.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairCyclicVoltageOrbitCoverage.olean" "$task/FairCyclicVoltageOrbitCoverage.lean" > "$task/FairCyclicVoltageOrbitCoverage.log" 2>&1; then
  printf 'Verified %s\n' 'FairCyclicVoltageOrbitCoverage'
else
  cat "$task/FairCyclicVoltageOrbitCoverage.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/TruncationReduction.olean" "$task/TruncationReduction.lean" > "$task/TruncationReduction.log" 2>&1; then
  printf 'Verified %s\n' 'TruncationReduction'
else
  cat "$task/TruncationReduction.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FiniteFairFamily.olean" "$task/FiniteFairFamily.lean" > "$task/FiniteFairFamily.log" 2>&1; then
  printf 'Verified %s\n' 'FiniteFairFamily'
else
  cat "$task/FiniteFairFamily.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FiniteFairDoubleWeightedAssembly.olean" "$task/FiniteFairDoubleWeightedAssembly.lean" > "$task/FiniteFairDoubleWeightedAssembly.log" 2>&1; then
  printf 'Verified %s\n' 'FiniteFairDoubleWeightedAssembly'
else
  cat "$task/FiniteFairDoubleWeightedAssembly.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairCyclicVoltageFairFamilies.olean" "$task/FairCyclicVoltageFairFamilies.lean" > "$task/FairCyclicVoltageFairFamilies.log" 2>&1; then
  printf 'Verified %s\n' 'FairCyclicVoltageFairFamilies'
else
  cat "$task/FairCyclicVoltageFairFamilies.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairCyclicVoltageHighSeedEdges.olean" "$task/FairCyclicVoltageHighSeedEdges.lean" > "$task/FairCyclicVoltageHighSeedEdges.log" 2>&1; then
  printf 'Verified %s\n' 'FairCyclicVoltageHighSeedEdges'
else
  cat "$task/FairCyclicVoltageHighSeedEdges.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairCyclicVoltageHighProjection.olean" "$task/FairCyclicVoltageHighProjection.lean" > "$task/FairCyclicVoltageHighProjection.log" 2>&1; then
  printf 'Verified %s\n' 'FairCyclicVoltageHighProjection'
else
  cat "$task/FairCyclicVoltageHighProjection.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairCyclicVoltageHighExternalCover.olean" "$task/FairCyclicVoltageHighExternalCover.lean" > "$task/FairCyclicVoltageHighExternalCover.log" 2>&1; then
  printf 'Verified %s\n' 'FairCyclicVoltageHighExternalCover'
else
  cat "$task/FairCyclicVoltageHighExternalCover.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairCyclicVoltageHighExternalCounts.olean" "$task/FairCyclicVoltageHighExternalCounts.lean" > "$task/FairCyclicVoltageHighExternalCounts.log" 2>&1; then
  printf 'Verified %s\n' 'FairCyclicVoltageHighExternalCounts'
else
  cat "$task/FairCyclicVoltageHighExternalCounts.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairCyclicVoltagePathReverse.olean" "$task/FairCyclicVoltagePathReverse.lean" > "$task/FairCyclicVoltagePathReverse.log" 2>&1; then
  printf 'Verified %s\n' 'FairCyclicVoltagePathReverse'
else
  cat "$task/FairCyclicVoltagePathReverse.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairCyclicVoltageHighVerticalCounts.olean" "$task/FairCyclicVoltageHighVerticalCounts.lean" > "$task/FairCyclicVoltageHighVerticalCounts.log" 2>&1; then
  printf 'Verified %s\n' 'FairCyclicVoltageHighVerticalCounts'
else
  cat "$task/FairCyclicVoltageHighVerticalCounts.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairCyclicBundleBalance.olean" "$task/FairCyclicBundleBalance.lean" > "$task/FairCyclicBundleBalance.log" 2>&1; then
  printf 'Verified %s\n' 'FairCyclicBundleBalance'
else
  cat "$task/FairCyclicBundleBalance.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairHamiltonianEndpointCounts.olean" "$task/FairHamiltonianEndpointCounts.lean" > "$task/FairHamiltonianEndpointCounts.log" 2>&1; then
  printf 'Verified %s\n' 'FairHamiltonianEndpointCounts'
else
  cat "$task/FairHamiltonianEndpointCounts.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairCyclicVoltageFairness.olean" "$task/FairCyclicVoltageFairness.lean" > "$task/FairCyclicVoltageFairness.log" 2>&1; then
  printf 'Verified %s\n' 'FairCyclicVoltageFairness'
else
  cat "$task/FairCyclicVoltageFairness.log"
  exit 1
fi
lean -j1 -M12000 --root="$task" "$task/AuditType.lean" > "$task/AuditType.log" 2>&1
cat "$task/AuditType.log"
printf "ISOLATED_BUILD_EXIT0\n" > "$task/complete.marker"
printf "ISOLATED_BUILD_EXIT0\n"
