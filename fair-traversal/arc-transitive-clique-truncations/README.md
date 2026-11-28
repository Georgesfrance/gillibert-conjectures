# Exact Fair characterization for arc-transitive clique truncations

Georges Gillibert (@Georgesfrance), assisted by Codex. No novelty claim.
**The full Fair Traversal catalogue conjecture remains OPEN.**

Let H be ANY finite simple d-regular graph, d>=3, which is genuinely
arc-transitive. Its clique truncation T has one vertex (v,u) for every
oriented edge v--u of H. All ports at the same v form a complete clique;
an external matching joins (v,u) to (u,v).

Then EXACTLY:
    Fair(T)  IF AND ONLY IF  H has a Hamiltonian path.

Fair means an actual nonempty finite family of Hamiltonian walks, with
repetitions permitted, in which EVERY actual edge occurs the same
POSITIVE INTEGER number of times. It is not approximate or fractional.

Exact final Lean theorem:
`GillibertFairTraversal.fair_cliqueTruncation_iff_traceable_of_arcTransitive_ge_three`
in [ArcTransitiveTruncationCharacterizationGeThree.lean](lean/ArcTransitiveTruncationCharacterizationGeThree.lean).
The inputs are only finiteness, decidable equality/adjacency, regularity,
d>=3, and actual arc-transitivity under automorphisms of H. Traceability
is the RIGHT-HAND SIDE of the equivalence, not an assertion proved for
every base. No vertex-number threshold is imposed.

The new d>=4 sufficiency theorem, with an actual base HP as input, is
`GillibertFairTraversal.fair_cliqueTruncation_of_traceable_arcTransitive`
in [ArcTransitiveTraceableTruncationFairness.lean](lean/ArcTransitiveTraceableTruncationFairness.lean).
No prescribed ports, block families, local transitivity, constant row
sums, min/max weights, local witnesses, rational point or coefficients
are supplied to that final theorem. They are ALL DERIVED internally.

PROOF ROUTE
* Necessity, already checked for any positive regular degree: uniform
  edge coverage forces one actual truncation HP to use at most N-1
  external edges, N=|V(H)|. Its projection visits every base vertex;
  the bound forces an actual base HP.
* For d>=4, average an arbitrary REAL weight under the finite lifted
  base-automorphism group. Actual arc-transitivity derives a common
  external weight beta, a common internal row D and common attained
  minimum/maximum internal values. Subtract the minimum from EVERY
  edge, including external edges, to get internal weights in[0,R].
* LOW is an actual HP built through each full fibre along the actual
  base HP. Free local endpoints give a certified gain R at BOTH ends:
      cost(LOW)>=(N-1)beta+N*D+2R.
* Degree>=4 DERIVES a chord to a genuinely internal base pivot. HIGH
  starts at one pivot port, traverses the prefix backwards, returns by
  the chord, traverses the residual pivot clique, then the suffix. All
  ports and joining edges are chosen and proved, not provided:
      cost(HIGH)>=N*beta+(N-1)*D+D+(B-D)/(d-3),
  where B is the sum of the two actual distinguished singleton-row
  weights. Their row gives B>=0 and D<=B+(d-3)R. The exact residual mean
  and the fixed-endpoint full-clique mean concern genuine walks.
* The certified charging identity chooses LOW or HIGH reaching
      (N*d-1)*(D+beta)/d.
  No beta>=0 assumption is used. The actual weighted degree-sum formula
  gives2*sum_edges(w)=N*d*(D+beta); with w=1 it gives the actual edge
  count. Uniform shifting preserves the target, and a real automorphism
  translate reaches it for the original weights.
* The certified GLOBAL weighted criterion constructs EXACT Fair:
  enumerate all actual HP incidence vectors, use real separation and
  Caratheodory, derive a rational linear left inverse and rational
  coefficients, clear the actual denominators, and repeat actual paths.
* For d=3, an actual base HP is explicitly lifted to a truncation HP;
  the earlier cubic arc-transitive two-orbit theorem gives Fair. The
  cubic theorem, new lift and d>=4 proof combine into the final d>=3 iff.

The sufficiency root and both characterization roots passed local and
independent exact-source checks, terminal exit0/no warnings, axioms
exactly propext, Classical.choice, Quot.sound. New action/geometry/
normalization/charging modules were independently checked as well.
The full local import closure is bundled; no sorry/admit/native_decide/
custom axioms outside comments/strings. Independent rechecks used the
same compiled dependencies, not a fresh installation.

Lean4.33.1; Mathlib0df444a360eaa60ab8c11dca51a86af692955474.
Compile local sources in manifest order with their folder on LEAN_PATH;
adapt the preserved environment-specific runners. No Standalone module
that redeclares the canonical truncation definitions is imported.

SCOPE: a complete structural characterization for this family. This
does NOT prove every arc-transitive base traceable or resolve Fair on
arbitrary finite connected vertex-transitive graphs. No official
exact-target OMA checker acceptance is claimed.
Conjecture credited to @Gillibert:
https://lefttosolve.com/p/gillibert-fair-traversal
