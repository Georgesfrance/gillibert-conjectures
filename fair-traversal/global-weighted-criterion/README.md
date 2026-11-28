# Fair Traversal from the GLOBAL real weighted Hamiltonian criterion

Georges Gillibert (@Georgesfrance), assisted by Codex. No novelty claim.
**The full Fair Traversal conjecture remains OPEN.**

Verified sufficient criterion for ANY finite simple graph G:
fix a positive RATIONAL c. Suppose for EVERY real weight w on unordered
vertex pairs there is an ACTUAL Hamiltonian walk p in G with
    weight_w(p) >= c * sum_{e in G.edgeSet} w(e).
Then G satisfies the EXACT catalogue Fair property: a nonempty finite
family of genuine Hamiltonian walks, repetitions allowed, with each
actual edge occurring exactly the same POSITIVE integer number of times.
Weights may be negative. The finite graph need not be transitive.

Exact theorem:
`GillibertFairTraversal.fair_of_forall_weighted_hamiltonian_witnesses`
in [HamiltonianWeightedCriterion.lean](lean/HamiltonianWeightedCriterion.lean).
Explicit inputs: finite vertices, decidable equality/adjacency, c>0,
and the GLOBAL weighted Hamiltonian witness for EVERY real weight.
That last input is a substantive condition and is NOT proved here for
all vertex-transitive graphs. A local port-clique estimate does not
discharge it. This archive is NOT a resolution of Fair Traversal.

No real/rational mixture, rational feasible point, rational polytope
theorem, supplied coefficients, or numerical solver correctness is
assumed. They are derived as follows:
1. All actual Hamiltonian walks are indexed by a finite type of paths
   with endpoints. Their rational0/1 edge-incidence vectors form a finite
   set. Actual walk cost equals incidence cost because path edges have
   no repetitions. Nonedges get target coordinate0.
2. If the uniform rational target were outside the real convex hull,
   finite-hull closedness and Hahn-Banach separation would supply a REAL
   weight for which no actual path reaches it, contradicting the input.
3. Caratheodory gives an affinely independent real convex representation.
   Augment the rational columns by a coordinate1. Their actual real
   independence derives an injective rational coefficient map and a
   RATIONAL linear left inverse. This recovers the real coefficients as
   rational values, not approximate substitutes.
4. A positive common natural denominator is explicitly derived from
   the finite rational denominators. Multiply coefficients and the
   positive uniform edge target to obtain natural multiplicities and
   positive integer coverage. Repeat the ACTUAL paths and reindex by
   Fin r. The final conclusion is exactly Fair as used by the catalogue.

Supporting rational-convex theorem:
`GillibertFairTraversal.rational_mem_convexHull_of_real_mem`
in [RationalConvexHull.lean](lean/RationalConvexHull.lean), for arbitrary
sets of rational vectors in a finite coordinate space.
Finite weighted criterion to rational hull:
`GillibertFairTraversal.rational_mem_finite_convexHull_of_forall_real_weights`
in [FiniteWeightedConvexCriterion.lean](lean/FiniteWeightedConvexCriterion.lean).

The final source and all new rationalization/denominator modules passed
local checks and independent exact-source rechecks, exit0, no warnings.
Final theorem axioms: propext, Classical.choice, Quot.sound. Full local
import closure is bundled, without sorry/admit/native_decide/custom
axioms outside comments and strings. Independent rechecks use the same
compiled dependencies, not a fresh installation.

Lean4.33.1; Mathlib0df444a360eaa60ab8c11dca51a86af692955474.
Compile local modules in manifest order with their folder on LEAN_PATH;
adapt the preserved environment-specific runners.

No official exact-target OMA checker acceptance is claimed. Conjecture
credited to @Gillibert: https://lefttosolve.com/p/gillibert-fair-traversal
