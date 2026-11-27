# Cubic counterexamples: a checked conditional reduction

Georges Gillibert (@Georgesfrance), assisted by Codex. No novelty claim.
The full Geodesic Deletion conjecture remains open.

For a finite connected cubic vertex-transitive simple graph G that FAILS
geodesic deletion, the following are proved in namespace GillibertGeodesicDeletion:

- cubic_counterexample_has_free_automorphism_action: every automorphism
  fixing a vertex fixes every vertex.
- cubic_counterexample_is_cayley: evaluation at any chosen vertex gives
  an actual graph isomorphism from a Cayley graph of the FULL automorphism
  group to G.
- cubic_counterexample_has_three_cayley_generators: its specified generator
  set has cardinality exactly three.
- cubic_counterexample_has_even_girth: G has even ordinary girth.

No claim that these three generators are all involutions is made here.
These are necessary conditions for a counterexample, not its existence.

All four theorems compiled locally, exit0, with only propext, Classical.choice,
Quot.sound. The root check log is included. This artifact does not claim an
independent root rerun or official OMA checker acceptance. Imported helpers
include the separately independently checked nontrivial-stabilizer theorem.

Environment: Lean4.33.1, Mathlib0df444a360eaa60ab8c11dca51a86af692955474.
The manifest lists the transitive local import closure in compile order;
Mathlib remains external. Reproduction requires adjusting local shell paths
and compiling the local modules in order. A fresh build elsewhere is pending.

Conjecture: https://lefttosolve.com/p/gillibert-geodesic-deletion ; credit @Gillibert.
This is a partial research artifact, not an exact-target solution submission.
