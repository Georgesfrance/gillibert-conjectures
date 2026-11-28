# Geodesic Deletion: normalized-square oriented double-run family

Georges Gillibert (@Georgesfrance), assisted by Codex. No novelty claim.
**The full catalogue conjecture remains OPEN.**

Let H be a finite group, G a connected simple cubic graph on H, with
EXACT adjacency v=u*m OR v=u*f OR v=u*f^-1. Suppose m*m=1, f*f!=1 and
EITHER m*(f*f)*m=f*f OR m*(f*f)*m=(f*f)^-1.
Then deleting the ENTIRE support of ANY shortest path leaves a connected
NONEMPTY induced graph. Endpoints and singleton paths are included.
There is NO girth restriction in the final theorem.

Exact final theorem:
`GillibertGeodesicDeletion.hasGeodesicDeletion_of_oriented_double_run_square_normalized`
in [OrientedDoubleRunSquareNormalizedDeletion.lean](lean/OrientedDoubleRunSquareNormalizedDeletion.lean).
Both commuting and inverting branches are bundled in full. The inversion
branch was independently checked and published earlier; the commuting
branch and their union add the other alternative.

The exact model, cubicity, connectedness and displayed generator relations
ARE hypotheses. Kernel containment/stability, normal-core coordinates,
surjectivity, vertex transitivity and a nontrivial graph automorphism are
DERIVED, not supplied as extra final assumptions.

Commuting proof, girth>=5: in the actual universal presented group,
N=<F^2,FM> is abelian and normal; U=N union N*F. If an evaluation-kernel
element meets the second coset, its image forces F into the abelian image
of N. The true generator relation then forces MF=FM. Two ACTUAL paths
1--F--FM and1--M--MF contradict ordinary girth>=5. Hence ker(eval) is in N.
Universal inversion F->F^-1,M->M restricts to n->(F*n*F^-1)^-1 on N.
Normality and inverse closure make the actual kernel stable. Connectedness
derives evaluation surjective. The constructed quotient MulEquiv is a
real graph automorphism fixing1 and moving f. Translations derive VT;
the previously verified cubic nontrivial-stabilizer theorem applies.

Inverting proof: the abelian normal core is <F^2,(FM)^2>, with at most
four cosets. The actual girth constraints eliminate the three nontrivial
kernel cosets. Universal inversion agrees with conjugation by FM on this
core, and descends to a real nontrivial graph stabilizer in the same way.
For both branches the prior cubic VT small-girth results remove the
girth>=5 premise. No classification of minimum six-words is assumed.

The commuting all-girth root and final union passed local and independent
exact-source checks: terminal exit0, no warnings, exactly
propext, Classical.choice, Quot.sound. Full local import closure included,
without sorry/admit/native_decide/custom axioms outside comments/strings.
Kernel axiom output is the proof evidence. Independent checks use the same
compiled dependencies, not a fresh installation.

Lean4.33.1; Mathlib0df444a360eaa60ab8c11dca51a86af692955474.
Compile local sources in manifest order with this folder on LEAN_PATH;
adapt the preserved environment-specific runners.

SCOPE: a complete restricted cubic Cayley family. This is NOT all cubic
VT graphs, all girth6 graphs, all nonabelian Cayley graphs or the full
catalogue. No official exact-target OMA acceptance is claimed.
Conjecture credited to @Gillibert:
https://lefttosolve.com/p/gillibert-geodesic-deletion
