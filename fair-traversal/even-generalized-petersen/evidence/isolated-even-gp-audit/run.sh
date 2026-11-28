#!/usr/bin/env bash
set -euo pipefail
export PATH=/root/erdos-lean-20261126/lean-4.33.1-linux/bin:$PATH
cd /root/erdos-lean-20261126/formal-conjectures
task='/mnt/c/Projets C/gillibert/fair-traversal/isolated-even-gp-audit'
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
if lean -j1 -M12000 --root="$task" -o "$task/FairEvenGPGraph.olean" "$task/FairEvenGPGraph.lean" > "$task/FairEvenGPGraph.log" 2>&1; then
  printf 'Verified %s\n' 'FairEvenGPGraph'
else
  cat "$task/FairEvenGPGraph.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairEvenGPQuartetOrder.olean" "$task/FairEvenGPQuartetOrder.lean" > "$task/FairEvenGPQuartetOrder.log" 2>&1; then
  printf 'Verified %s\n' 'FairEvenGPQuartetOrder'
else
  cat "$task/FairEvenGPQuartetOrder.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairCyclicTwoGeneratorCoordinates.olean" "$task/FairCyclicTwoGeneratorCoordinates.lean" > "$task/FairCyclicTwoGeneratorCoordinates.log" 2>&1; then
  printf 'Verified %s\n' 'FairCyclicTwoGeneratorCoordinates'
else
  cat "$task/FairCyclicTwoGeneratorCoordinates.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairCyclicVoltageIndexStep.olean" "$task/FairCyclicVoltageIndexStep.lean" > "$task/FairCyclicVoltageIndexStep.log" 2>&1; then
  printf 'Verified %s\n' 'FairCyclicVoltageIndexStep'
else
  cat "$task/FairCyclicVoltageIndexStep.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairCyclicTwoGeneratorOrder.olean" "$task/FairCyclicTwoGeneratorOrder.lean" > "$task/FairCyclicTwoGeneratorOrder.log" 2>&1; then
  printf 'Verified %s\n' 'FairCyclicTwoGeneratorOrder'
else
  cat "$task/FairCyclicTwoGeneratorOrder.log"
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
if lean -j1 -M12000 --root="$task" -o "$task/FairCyclicVoltageEnumerationEdges.olean" "$task/FairCyclicVoltageEnumerationEdges.lean" > "$task/FairCyclicVoltageEnumerationEdges.log" 2>&1; then
  printf 'Verified %s\n' 'FairCyclicVoltageEnumerationEdges'
else
  cat "$task/FairCyclicVoltageEnumerationEdges.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairEvenGPSpokeSaturatedPath.olean" "$task/FairEvenGPSpokeSaturatedPath.lean" > "$task/FairEvenGPSpokeSaturatedPath.log" 2>&1; then
  printf 'Verified %s\n' 'FairEvenGPSpokeSaturatedPath'
else
  cat "$task/FairEvenGPSpokeSaturatedPath.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairEvenGPActions.olean" "$task/FairEvenGPActions.lean" > "$task/FairEvenGPActions.log" 2>&1; then
  printf 'Verified %s\n' 'FairEvenGPActions'
else
  cat "$task/FairEvenGPActions.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/AutEdgeAction.olean" "$task/AutEdgeAction.lean" > "$task/AutEdgeAction.log" 2>&1; then
  printf 'Verified %s\n' 'AutEdgeAction'
else
  cat "$task/AutEdgeAction.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairEvenGPEdgeClasses.olean" "$task/FairEvenGPEdgeClasses.lean" > "$task/FairEvenGPEdgeClasses.log" 2>&1; then
  printf 'Verified %s\n' 'FairEvenGPEdgeClasses'
else
  cat "$task/FairEvenGPEdgeClasses.log"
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
if lean -j1 -M12000 --root="$task" -o "$task/FairEvenGPSpokeSaturatedSeed.olean" "$task/FairEvenGPSpokeSaturatedSeed.lean" > "$task/FairEvenGPSpokeSaturatedSeed.log" 2>&1; then
  printf 'Verified %s\n' 'FairEvenGPSpokeSaturatedSeed'
else
  cat "$task/FairEvenGPSpokeSaturatedSeed.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairCyclicVoltageEnumerationCounts.olean" "$task/FairCyclicVoltageEnumerationCounts.lean" > "$task/FairCyclicVoltageEnumerationCounts.log" 2>&1; then
  printf 'Verified %s\n' 'FairCyclicVoltageEnumerationCounts'
else
  cat "$task/FairCyclicVoltageEnumerationCounts.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairEvenGPOneSpokePath.olean" "$task/FairEvenGPOneSpokePath.lean" > "$task/FairEvenGPOneSpokePath.log" 2>&1; then
  printf 'Verified %s\n' 'FairEvenGPOneSpokePath'
else
  cat "$task/FairEvenGPOneSpokePath.log"
  exit 1
fi
if lean -j1 -M12000 --root="$task" -o "$task/FairEvenGPFairness.olean" "$task/FairEvenGPFairness.lean" > "$task/FairEvenGPFairness.log" 2>&1; then
  printf 'Verified %s\n' 'FairEvenGPFairness'
else
  cat "$task/FairEvenGPFairness.log"
  exit 1
fi
lean -j1 -M12000 --root="$task" "$task/AuditType.lean" > "$task/AuditType.log" 2>&1
cat "$task/AuditType.log"
printf "ISOLATED_BUILD_EXIT0\n" > "$task/complete.marker"
printf "ISOLATED_BUILD_EXIT0\n"
