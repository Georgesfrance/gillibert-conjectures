# Exact integer-weight criterion for Fair

Georges Gillibert (@Georgesfrance), assisted by Codex. No novelty claim.
**The full connected vertex-transitive conjecture remains OPEN.**

For ANY finite simple graph G with n>=2 vertices and m>0 actual edges,
Fair(G) is equivalent to the following PURE INTEGER statement:

For EVERY natural edge weighting z, there is an ACTUAL Hamiltonian path P
such that m*cost_z(P) >= (n-1)*sum_edges(z).

Exact theorem:
`GillibertFairTraversal.fair_iff_natural_cross_multiplied_hamiltonian_bound`.
Its exact negation is also proved:
`GillibertFairTraversal.not_fair_iff_natural_strict_separator`.
Thus not Fair is equivalent to a natural weighting z for which EVERY
actual HP satisfies m*cost_z(P) < (n-1)*sum_edges(z).
Both are in [FairNaturalIntegerCriterion.lean](lean/FairNaturalIntegerCriterion.lean).

No divisions or real costs occur in those final statements. The Sym2 V
weight function may also assign weights to nonedges; these have no effect.
No connectedness, regularity, vertex transitivity or prior HP premise is
assumed in the equivalence. Absence of HPs is handled without an extra
premise: the universal witness condition already fails for zero weights.

The proof builds the FINITE index of actual Hamiltonian paths, with
rational0/1 incidence vectors and common mass n-1. The uniform rational
target has the same mass. A real strict separator gives a rational one
by density in a finite intersection of open linear inequalities. A
uniform shift preserves the gap by equal mass, makes all weights
nonnegative, and exact denominator clearing constructs natural weights.
The previously verified real criterion then yields exact positive INTEGER
path multiplicities. No rational/natural separator or mixture is supplied
as an extra input to the graph-level theorem.

This gives a finite exact CERTIFICATE FORMAT, not a bound on the needed
integer sizes or an efficient decision algorithm. The universal witness
claim is still unproved for all connected VT graphs; even zero weights
already require a Hamiltonian path. No VT counterexample is asserted.

Six new modules /15 printed declarations passed final local and
independent exact-source checks: terminal exit0, no warnings, exactly
propext, Classical.choice, Quot.sound. No sorryAx/custom axioms or
native_decide. The full local import closure is included and scanned.
Lean4.33.1; Mathlib0df444a360eaa60ab8c11dca51a86af692955474.
Independent rechecks used the same compiled dependencies, not a fresh
installation. Compile sources in manifest order and adapt the preserved
environment-specific runners. No official exact-target OMA acceptance.

Related prior ordinary research, including edge-orbit separation criteria
and special abelian-group constructions, is credited to @lucasfreund2-cmd:
https://github.com/lucasfreund2-cmd/open-math-agents/blob/895effb095a9e76d19ba4c4d76c7ebfe64263462/research/fair-traversal-2026-11-27/structural-results.md
That whole special-case argument is not claimed formalized here.
Conjecture credited to @Gillibert:
https://lefttosolve.com/p/gillibert-fair-traversal
