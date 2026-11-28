# Fair of homogeneous parallel-port clique truncations

Georges Gillibert (@Georgesfrance), assisted by Codex. No novelty claim.
**Full catalogue Fair remains OPEN.**

Let H be ANY finite simple d-regular ARC-TRANSITIVE graph, d>=2, and let
m>=2. The actual new graph has vertices H.Dart x Fin m. Distinct ports
over the same base vertex form a complete clique; the unique external
mate of (a,i) is (a.symm,i). Fibre size and degree are d*m.

EXACT characterization: Fair of this actual graph holds IF AND ONLY IF
H has an actual Hamiltonian path.

Exact final theorem:
`GillibertFairTraversal.fair_parallelCliqueTruncation_iff_traceable_of_arcTransitive`
in [ArcTransitiveParallelTruncationCharacterization.lean](lean/ArcTransitiveParallelTruncationCharacterization.lean).
Base traceability is the RIGHT-HAND CONDITION, not a theorem asserted for
every arc-transitive base. No order threshold is imposed. The theorem is
not all VT graphs and is not a proof of Lovasz's conjecture.

Necessity is independently proved for EVERY positive-degree regular base
and positive copy count, WITHOUT symmetry: actual Fair averaging gives a
member with fewer than |V(H)| external matching steps. Its actual block
projection is a covering walk of length at most |V(H)|-1 and hence an HP.
Cardinalities, projection and edge counts are DERIVED in the model.

Sufficiency uses genuine LOW and HIGH Hamiltonian paths. LOW follows the
actual base HP, with two free endpoint gains. HIGH starts at a singleton
port over v1, crosses copy0 to v0, fills that clique, returns through a
DISTINCT copy1 to the residual v1 fibre, then follows v2,... in order.
All ports, distinctness, supports, matching links and walks are derived.
No chord, supplied block family or geometric witness is assumed.

The actual Aut(H) x Perm(Fin m) action derives local weighted transitivity,
common rows, shared attained extrema and matching weight. After one uniform
weight shift, the exact numeric envelope combines LOW/HIGH, with no
beta>=0 premise. Actual weighted handshake gives total edge weight and
the exact uniform coefficient. Finite averaging, real separation, rational
coefficient derivation and denominator clearing give the EXACT positive
INTEGER Fair multiset, not just a fractional profile.

Final theorem local and independent checks: exit0, no warnings, exactly
propext, Classical.choice, Quot.sound. All new intermediate modules were
independently checked in staged batches; the full source closure is frozen
and hash-checked. No sorry/admit/native_decide/custom axioms in proof code.
Lean4.33.1; Mathlib0df444a360eaa60ab8c11dca51a86af692955474.
Rechecks use the same compiled dependencies, not a fresh installation.
Compile local sources in manifest order with the lean directory on
LEAN_PATH. The runners preserve original environment-specific commands.

The quotient HP condition remains genuinely OPEN in general. The direct
model is formally covered; an arbitrary graph's identification with this
model must still be established before applying this theorem. No official
exact-target OMA acceptance is claimed. Conjecture credited to @Gillibert:
https://lefttosolve.com/p/gillibert-fair-traversal
