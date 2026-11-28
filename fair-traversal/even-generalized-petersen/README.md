# Fair for an infinite generalized Petersen family

Georges Gillibert (@Georgesfrance), assisted by Codex. No novelty claim.
**Full Fair Traversal remains OPEN. This is a parameter family.**

For m>=2, 0<k<2m and k^2 congruent to +1 or -1 modulo 2m, the actual
graph GP(2m,k) is Fair. Oddness of k is DERIVED from the square congruence.
Vertices are (layer,i), i in Z/(2m); outer edges step1, inner edges
step k, and spokes join layers at equal indices. There are 4m vertices.
The ring length is 2m and the total vertex count is 4m.

Checked theorem:
`GillibertFairTraversal.EvenGP.fair_even_generalized_petersen_of_square`
in [FairEvenGPSquareFairness.lean](lean/FairEvenGPSquareFairness.lean).
No Hamiltonian path, edge profile, averaging action, vertex-transitivity,
or Fair base graph is supplied as a premise. Both paths, their counts,
and the finite group of actual graph automorphisms are constructed.

Write n=2m. LOW has one spoke; HIGH has all n spokes. HIGH orders real
quartets v_(2j),u_(2j),u_(2j+1),v_(2j+1). A proved bijective cyclic
two-generator ordering makes every join an actual inner edge. LOW
traverses each ring with one edge omitted, crossing its single spoke.

Translations and a layer swap with index multiplication by k are actual
automorphisms. A finite subgroup preserving the two edge classes acts
transitively on their n spokes and 2n remaining edges. Averaging n+1
copies of LOW and 2n-4 copies of HIGH gives the same positive integer
coverage on EVERY actual edge. The final indexed family is natural-valued.

The broader spoke-saturated HP construction requires only m>=2,
0<k<2m and odd k. Its path conclusion alone does not imply Fair.

Verification covers all 27 local proof modules from exact source bytes.
The first 26 were rebuilt in isolation; the final SquareFairness
corollary was then compiled against those isolated dependencies. The
theorem type and its axioms were checked in the same environment.
Manifests, source hashes, logs and runners document both build stages.
Final axioms: propext, Classical.choice, Quot.sound only.
No sorry, admit, custom axiom or native_decide in the archived local proofs.
Lean4.33.1; Mathlib0df444a360eaa60ab8c11dca51a86af692955474.
Runner paths are local and must be adapted for another environment.

This archive does not cover odd ring lengths, exceptional VT generalized
Petersen cases outside the congruence, or arbitrary vertex-transitive
graphs. It is not an official full-target OMA submission or acceptance.
Original conjecture credited to @Gillibert:
https://lefttosolve.com/p/gillibert-fair-traversal
