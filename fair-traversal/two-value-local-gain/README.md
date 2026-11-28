# Fair Traversal research: a two-value local weighted gain

Georges Gillibert (@Georgesfrance), assisted by Codex. No novelty claim.
**The full Fair Traversal catalogue conjecture remains OPEN.**

These are local clique lemmas for a proposed weighted construction.
They do not assert Fair for every vertex-transitive graph, or even by
themselves prove Fair for a clique truncation.

The final lemma concerns a complete graph K_d with real edge weights lo<hi.
The edges of weight hi form a k-regular graph G, where 1<=k<d-1.
From ANY prescribed starting vertex there is an actual Hamiltonian path
with weight at least D+(hi-lo), where
D=(d-1)*lo+k*(hi-lo) is the common weighted row sum. Negative lo is allowed.

Exact Lean theorem:
`GillibertFairTraversal.TwoValueFreeGain.exists_weighted_hamiltonian_gain`
in [TwoValueWeightedFreeGain.lean](lean/TwoValueWeightedFreeGain.lean).
The weight is a genuine sum of weights of undirected walk edges, not a
surrogate bound. The file proves its exact length/heavy-count decomposition.

Two combinatorial ingredients are also certified:

* `GillibertFairTraversal.FixedStartHeavyPath.exists_long_path_from_regular_connected_noncomplete`
  in [FixedStartRegularHeavyPath.lean](lean/FixedStartRegularHeavyPath.lean):
  a finite connected k-regular noncomplete graph has a simple path of
  length at least k+1 beginning at any prescribed vertex.
* `GillibertFairTraversal.CompleteHeavyPath.regular_heavy_hamiltonian_from`
  in [CompleteGraphHeavyHamiltonianPath.lean](lean/CompleteGraphHeavyHamiltonianPath.lean):
  for ANY k-regular heavy graph on d vertices, 1<=k<d-1, a Hamiltonian
  path in K_d from any prescribed vertex uses at least k+1 heavy edges.
  Heavy-graph connectedness is not assumed.

Proof: terminal rotations of a longest path with fixed start show that
the equality case has a closed clique as support. A noncomplete connected
graph contradicts this. In the disconnected equality case, append an
external heavy edge through a complete-graph join. Extend the resulting
simple seed to a Hamiltonian complete-graph path without losing heavy edges.
The exact real-weight identity then gives the range-sized local gain.

All three final source files passed local checks and independent source
rechecks with exit 0 and no warnings. Axioms of all three stated theorems:
propext, Classical.choice, Quot.sound. No sorry/admit/native_decide/custom
axiom occurs outside comments and strings in the local source closure.
The terminal-rotation path lemma uses only propext and Quot.sound.

Scope: arbitrary multi-value weights, the global charging construction,
and the exact finite fair multiset are not concluded by these three
theorems. Neither general Hamiltonian-path existence for vertex-transitive
graphs nor the full catalogue conjecture has been proved here.
These are research artifacts, not official OMA checker acceptance.

Environment: Lean 4.33.1;
Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Compile the three local modules in manifest order with the source folder
on LEAN_PATH; adapt the preserved runners to your checkout.
Independent rechecks use the same environment and compiled dependencies.

Conjecture credited to @Gillibert:
https://lefttosolve.com/p/gillibert-fair-traversal
