# Geodesic Deletion: a complete restricted class

Georges Gillibert (@Georgesfrance), assisted by Codex. No novelty claim.
**The full catalogue conjecture remains OPEN.**

Let G be a finite connected simple cubic graph on a group H, with adjacency
EXACTLY right multiplication by three distinct involutions m,f,g. Suppose
the ordinary girth is SIX and, at the identity, the minimum-cycle neighbour
pairs are {m,f} and {m,g}, while {f,g} is not a minimum-cycle pair.
Then deleting the ENTIRE vertex support of any shortest path leaves a
connected NONEMPTY induced graph. Endpoints and one-vertex paths are included.

Exact Lean theorem:
`GillibertGeodesicDeletion.hasGeodesicDeletion_of_three_involution_two_pair_source`
in [the root source](lean/ThreeInvolutionTwoPairSourceDeletion.lean).

The final signature does NOT assume free automorphism action, a local
stabilizer swap, an equivariant matching, a cycle chart, label coherence,
or any minimum-counterexample data. Vertex transitivity and the canonical
matching facts are derived from the stated graph and source-pair hypotheses.
The generic helper has extra hypotheses; the final source theorem derives them.

Both the root run and an independent full-source review/recheck terminated
exit0, without warnings. Printed axioms: propext, Classical.choice, Quot.sound.
The log files and exact local import closure are included. No sorry,
admit, native_decide or custom axiom tokens occur outside comments/strings
in the bundled sources. Kernel axiom evidence is the decisive proof check.

Proof route: the source pairs define a canonical matching. Actual minimum
hexagons force coherent factor labels in the three-involution case. The
unused factor yields a residual bypass with specified endpoints. A genuine
left translation exchanges the first matching edge of a minimum bad geodesic;
reflected-prefix uncrossing contradicts its minimality. Nil/edge cases and
nonemptiness are covered in the generic induction. All prerequisites are derived.

Scope limits: this is NOT all cubic graphs of girth six, NOT the oriented
generator case {m,f,f^-1}, and NOT the full Geodesic Deletion conjecture.
There is no claim of an official OMA exact-target checker acceptance.
The label-coherence argument cannot simply be extended to girth eight.

Environment: Lean4.33.1; Mathlib0df444a360eaa60ab8c11dca51a86af692955474.
Compile local dependencies in manifest order with their folder on LEAN_PATH,
then the root; adjust the preserved shell runner paths to the local checkout.
A clean rebuild in a different environment has not yet been performed.

Conjecture credited to @Gillibert:
https://lefttosolve.com/p/gillibert-geodesic-deletion
