#!/usr/bin/env bash
set -euo pipefail
export PATH=/root/erdos-lean-20261126/lean-4.33.1-linux/bin:$PATH
cd /root/erdos-lean-20261126/formal-conjectures
task='/mnt/c/Projets C/gillibert/fair-traversal/isolated-odd-gp-involutory-audit'
export LEAN_PATH="$task:$(lake env printenv LEAN_PATH)"
lean --version > "$task/environment.log"
git -C .lake/packages/mathlib rev-parse HEAD >> "$task/environment.log"
if lean -j1 -M12000 --root="$task" -o "$task/FairCyclicVoltageGraph.olean" "$task/FairCyclicVoltageGraph.lean" > "$task/FairCyclicVoltageGraph.log" 2>&1; then
  printf 'Verified %s\n' 'FairCyclicVoltageGraph'
else
  cat "$task/FairCyclicVoltageGraph.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairCyclicVoltageResidueStep.olean" "$task/FairCyclicVoltageResidueStep.lean" > "$task/FairCyclicVoltageResidueStep.log" 2>&1; then
  printf 'Verified %s\n' 'FairCyclicVoltageResidueStep'
else
  cat "$task/FairCyclicVoltageResidueStep.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairOddGPCRTGraph.olean" "$task/FairOddGPCRTGraph.lean" > "$task/FairOddGPCRTGraph.log" 2>&1; then
  printf 'Verified %s\n' 'FairOddGPCRTGraph'
else
  cat "$task/FairOddGPCRTGraph.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairOddGPCRTSegments.olean" "$task/FairOddGPCRTSegments.lean" > "$task/FairOddGPCRTSegments.log" 2>&1; then
  printf 'Verified %s\n' 'FairOddGPCRTSegments'
else
  cat "$task/FairOddGPCRTSegments.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairOddGPCRTCycles.olean" "$task/FairOddGPCRTCycles.lean" > "$task/FairOddGPCRTCycles.log" 2>&1; then
  printf 'Verified %s\n' 'FairOddGPCRTCycles'
else
  cat "$task/FairOddGPCRTCycles.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairOddGPCRTCycleEdges.olean" "$task/FairOddGPCRTCycleEdges.lean" > "$task/FairOddGPCRTCycleEdges.log" 2>&1; then
  printf 'Verified %s\n' 'FairOddGPCRTCycleEdges'
else
  cat "$task/FairOddGPCRTCycleEdges.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairOddGPCRTCutOrder.olean" "$task/FairOddGPCRTCutOrder.lean" > "$task/FairOddGPCRTCutOrder.log" 2>&1; then
  printf 'Verified %s\n' 'FairOddGPCRTCutOrder'
else
  cat "$task/FairOddGPCRTCutOrder.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairCyclicVoltagePathChart.olean" "$task/FairCyclicVoltagePathChart.lean" > "$task/FairCyclicVoltagePathChart.log" 2>&1; then
  printf 'Verified %s\n' 'FairCyclicVoltagePathChart'
else
  cat "$task/FairCyclicVoltagePathChart.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairCyclicVoltageEnumerationWalk.olean" "$task/FairCyclicVoltageEnumerationWalk.lean" > "$task/FairCyclicVoltageEnumerationWalk.log" 2>&1; then
  printf 'Verified %s\n' 'FairCyclicVoltageEnumerationWalk'
else
  cat "$task/FairCyclicVoltageEnumerationWalk.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairCyclicVoltageIndexStep.olean" "$task/FairCyclicVoltageIndexStep.lean" > "$task/FairCyclicVoltageIndexStep.log" 2>&1; then
  printf 'Verified %s\n' 'FairCyclicVoltageIndexStep'
else
  cat "$task/FairCyclicVoltageIndexStep.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairOddGPCRTLinearEdges.olean" "$task/FairOddGPCRTLinearEdges.lean" > "$task/FairOddGPCRTLinearEdges.log" 2>&1; then
  printf 'Verified %s\n' 'FairOddGPCRTLinearEdges'
else
  cat "$task/FairOddGPCRTLinearEdges.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairOddGPCRTBandPartition.olean" "$task/FairOddGPCRTBandPartition.lean" > "$task/FairOddGPCRTBandPartition.log" 2>&1; then
  printf 'Verified %s\n' 'FairOddGPCRTBandPartition'
else
  cat "$task/FairOddGPCRTBandPartition.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairOddGPCRTGlobalOrder.olean" "$task/FairOddGPCRTGlobalOrder.lean" > "$task/FairOddGPCRTGlobalOrder.log" 2>&1; then
  printf 'Verified %s\n' 'FairOddGPCRTGlobalOrder'
else
  cat "$task/FairOddGPCRTGlobalOrder.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairOddGPCRTGlobalPath.olean" "$task/FairOddGPCRTGlobalPath.lean" > "$task/FairOddGPCRTGlobalPath.log" 2>&1; then
  printf 'Verified %s\n' 'FairOddGPCRTGlobalPath'
else
  cat "$task/FairOddGPCRTGlobalPath.log"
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
if lean -j1 -M12000 --root="$task" -o "$task/FairCutCyclePredicateCount.olean" "$task/FairCutCyclePredicateCount.lean" > "$task/FairCutCyclePredicateCount.log" 2>&1; then
  printf 'Verified %s\n' 'FairCutCyclePredicateCount'
else
  cat "$task/FairCutCyclePredicateCount.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairOddGPCRTSpokeCycleCounts.olean" "$task/FairOddGPCRTSpokeCycleCounts.lean" > "$task/FairOddGPCRTSpokeCycleCounts.log" 2>&1; then
  printf 'Verified %s\n' 'FairOddGPCRTSpokeCycleCounts'
else
  cat "$task/FairOddGPCRTSpokeCycleCounts.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairFiniteBlockPredicateCount.olean" "$task/FairFiniteBlockPredicateCount.lean" > "$task/FairFiniteBlockPredicateCount.log" 2>&1; then
  printf 'Verified %s\n' 'FairFiniteBlockPredicateCount'
else
  cat "$task/FairFiniteBlockPredicateCount.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairOddGPCRTGlobalSpokeCounts.olean" "$task/FairOddGPCRTGlobalSpokeCounts.lean" > "$task/FairOddGPCRTGlobalSpokeCounts.log" 2>&1; then
  printf 'Verified %s\n' 'FairOddGPCRTGlobalSpokeCounts'
else
  cat "$task/FairOddGPCRTGlobalSpokeCounts.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairOddGPCRTActions.olean" "$task/FairOddGPCRTActions.lean" > "$task/FairOddGPCRTActions.log" 2>&1; then
  printf 'Verified %s\n' 'FairOddGPCRTActions'
else
  cat "$task/FairOddGPCRTActions.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/AutEdgeAction.olean" "$task/AutEdgeAction.lean" > "$task/AutEdgeAction.log" 2>&1; then
  printf 'Verified %s\n' 'AutEdgeAction'
else
  cat "$task/AutEdgeAction.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairOddGPCRTEdgeClasses.olean" "$task/FairOddGPCRTEdgeClasses.lean" > "$task/FairOddGPCRTEdgeClasses.log" 2>&1; then
  printf 'Verified %s\n' 'FairOddGPCRTEdgeClasses'
else
  cat "$task/FairOddGPCRTEdgeClasses.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairGeneralizedPetersenGraph.olean" "$task/FairGeneralizedPetersenGraph.lean" > "$task/FairGeneralizedPetersenGraph.log" 2>&1; then
  printf 'Verified %s\n' 'FairGeneralizedPetersenGraph'
else
  cat "$task/FairGeneralizedPetersenGraph.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairGeneralizedPetersenRimEdges.olean" "$task/FairGeneralizedPetersenRimEdges.lean" > "$task/FairGeneralizedPetersenRimEdges.log" 2>&1; then
  printf 'Verified %s\n' 'FairGeneralizedPetersenRimEdges'
else
  cat "$task/FairGeneralizedPetersenRimEdges.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairGeneralizedPetersenOneSpokePath.olean" "$task/FairGeneralizedPetersenOneSpokePath.lean" > "$task/FairGeneralizedPetersenOneSpokePath.log" 2>&1; then
  printf 'Verified %s\n' 'FairGeneralizedPetersenOneSpokePath'
else
  cat "$task/FairGeneralizedPetersenOneSpokePath.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairGeneralizedPetersenCRT.olean" "$task/FairGeneralizedPetersenCRT.lean" > "$task/FairGeneralizedPetersenCRT.log" 2>&1; then
  printf 'Verified %s\n' 'FairGeneralizedPetersenCRT'
else
  cat "$task/FairGeneralizedPetersenCRT.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/TruncationReduction.olean" "$task/TruncationReduction.lean" > "$task/TruncationReduction.log" 2>&1; then
  printf 'Verified %s\n' 'TruncationReduction'
else
  cat "$task/TruncationReduction.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairGraphIsoTransport.olean" "$task/FairGraphIsoTransport.lean" > "$task/FairGraphIsoTransport.log" 2>&1; then
  printf 'Verified %s\n' 'FairGraphIsoTransport'
else
  cat "$task/FairGraphIsoTransport.log"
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
if lean -j1 -M12000 --root="$task" -o "$task/TwoWeightedOrbitFairness.olean" "$task/TwoWeightedOrbitFairness.lean" > "$task/TwoWeightedOrbitFairness.log" 2>&1; then
  printf 'Verified %s\n' 'TwoWeightedOrbitFairness'
else
  cat "$task/TwoWeightedOrbitFairness.log"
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
if lean -j1 -M12000 --root="$task" -o "$task/TwoWeightedOrbitWalkFairness.olean" "$task/TwoWeightedOrbitWalkFairness.lean" > "$task/TwoWeightedOrbitWalkFairness.log" 2>&1; then
  printf 'Verified %s\n' 'TwoWeightedOrbitWalkFairness'
else
  cat "$task/TwoWeightedOrbitWalkFairness.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairEvenGPOrbitAssembly.olean" "$task/FairEvenGPOrbitAssembly.lean" > "$task/FairEvenGPOrbitAssembly.log" 2>&1; then
  printf 'Verified %s\n' 'FairEvenGPOrbitAssembly'
else
  cat "$task/FairEvenGPOrbitAssembly.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairOddCRTOrbitAssembly.olean" "$task/FairOddCRTOrbitAssembly.lean" > "$task/FairOddCRTOrbitAssembly.log" 2>&1; then
  printf 'Verified %s\n' 'FairOddCRTOrbitAssembly'
else
  cat "$task/FairOddCRTOrbitAssembly.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairOddGPCRTFairness.olean" "$task/FairOddGPCRTFairness.lean" > "$task/FairOddGPCRTFairness.log" 2>&1; then
  printf 'Verified %s\n' 'FairOddGPCRTFairness'
else
  cat "$task/FairOddGPCRTFairness.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairOddInvolutoryArithmetic.olean" "$task/FairOddInvolutoryArithmetic.lean" > "$task/FairOddInvolutoryArithmetic.log" 2>&1; then
  printf 'Verified %s\n' 'FairOddInvolutoryArithmetic'
else
  cat "$task/FairOddInvolutoryArithmetic.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairGeneralizedPetersenSign.olean" "$task/FairGeneralizedPetersenSign.lean" > "$task/FairGeneralizedPetersenSign.log" 2>&1; then
  printf 'Verified %s\n' 'FairGeneralizedPetersenSign'
else
  cat "$task/FairGeneralizedPetersenSign.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairOddGeneralizedPetersenFairness.olean" "$task/FairOddGeneralizedPetersenFairness.lean" > "$task/FairOddGeneralizedPetersenFairness.log" 2>&1; then
  printf 'Verified %s\n' 'FairOddGeneralizedPetersenFairness'
else
  cat "$task/FairOddGeneralizedPetersenFairness.log"
  exit 1
fi
lean -j1 -M12000 --root="$task" "$task/AuditType.lean" > "$task/AuditType.log" 2>&1
cat "$task/AuditType.log"
printf "ISOLATED_BUILD_EXIT0\n" > "$task/complete.marker"
printf "ISOLATED_BUILD_EXIT0\n"
