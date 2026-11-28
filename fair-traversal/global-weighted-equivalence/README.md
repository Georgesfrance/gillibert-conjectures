# Exact global weighted characterization of Fair

Georges Gillibert (@Georgesfrance), assisted by Codex. No novelty claim.
**The full vertex-transitive catalogue conjecture remains OPEN.**

For ANY finite simple graph G with n>=2 vertices and m>0 actual edges,
the exact catalogue Fair multiset property is equivalent to:

For EVERY REAL edge weighting w, there exists an ACTUAL Hamiltonian path P
whose weight is at least ((n-1)/m) times the sum of w over all actual edges.

No regularity, symmetry, connectedness or prior traceability premise is
needed for this equivalence. The witness condition itself is not proved
for all connected VT graphs. Weights can have either sign.

Exact theorem:
`GillibertFairTraversal.fair_iff_uniform_weighted_hamiltonian_bound`
in [FairUniformWeightedEquivalence.lean](lean/FairUniformWeightedEquivalence.lean).
The same file proves `not_fair_of_strict_weighted_separator`: a real weight
with every actual HP bounded by B strictly below the uniform target gives
not Fair. Its universal HP bound must still be established for any graph
to which this obstruction is applied; no finite graph counterexample is
asserted by this general theorem.

Necessity: sum actual path weights in a Fair family by edges to obtain
k times total edge weight. At least one actual family member attains this
average. The positive rational coefficient k/r is derived, then calibrated
to (n-1)/m using the two constant weightings +1 and -1.
Sufficiency: the previously checked real separation argument puts the
uniform incidence vector in the real HP hull. Rational coefficients are
DERIVED by a rational linear-algebra argument and cleared to positive
INTEGER path multiplicities. No rational mixture is assumed as input.

The seven new declarations passed local checks with no warnings. Final
exact sources were independently rechecked. Final theorem axioms are
exactly propext, Classical.choice, Quot.sound; no sorryAx/custom axioms.
The complete local import closure is included; proof code is checked for
sorry/admit/native_decide/custom axioms. Lean4.33.1 and
Mathlib0df444a360eaa60ab8c11dca51a86af692955474. Rechecks used the same
compiled dependencies, not a fresh installation. Compile sources in
manifest order with the lean directory on LEAN_PATH; the runner preserves
the original environment-specific commands.

This is a complete equivalent CRITERION, not a proof that the criterion
holds throughout the catalogue class. No official exact-target OMA
acceptance is claimed. Conjecture credited to @Gillibert:
https://lefttosolve.com/p/gillibert-fair-traversal
