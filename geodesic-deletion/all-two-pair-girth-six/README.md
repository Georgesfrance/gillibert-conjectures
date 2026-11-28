# Geodesic Deletion: all cubic VT two-pair graphs of girth six

Georges Gillibert (@Georgesfrance), assisted by Codex. No novelty claim.
**The full catalogue conjecture remains OPEN.**

Let G be a finite connected simple cubic vertex-transitive graph of ordinary
girth SIX. At a vertex u, let a,b,c be its three neighbours. Suppose actual
minimum cycles through u realize the neighbour pairs {a,b} and {a,c},
but no minimum cycle realizes {b,c}. Then deleting the ENTIRE support of
ANY shortest simple path leaves a connected NONEMPTY induced graph.
Endpoints, one-vertex paths and all path lengths are covered.

Exact Lean theorem:
`GillibertGeodesicDeletion.hasGeodesicDeletion_of_cubic_two_pair_source_girth_six`
in [AllTwoPairGirthSixDeletion.lean](lean/AllTwoPairGirthSixDeletion.lean).
The final theorem assumes no Cayley presentation, no free action, no
generator orders, no auxiliary matching, and no supplied hexagon chart.

Proof route: a putative counterexample has free full automorphism action,
so evaluation identifies it with the Cayley graph on its FULL automorphism
group. The three generators are inverse-closed. The all-involution branch
was already excluded by the three-involution source theorem. The remaining
branch consists of one involution m and a genuine inverse pair f,f^-1.
The canonical common neighbour gives an equivariant matching, identifying
the involution with the common minimum-cycle neighbour. Actual source
pairs transport to the oriented class, where minimum hexagons supply the
relation and genuine translations of bad geodesics yield a contradiction.

The oriented source theorem is also included:
`GillibertGeodesicDeletion.hasGeodesicDeletion_of_oriented_two_pair_source`
in [OrientedTwoPairSourceDeletion.lean](lean/OrientedTwoPairSourceDeletion.lean).
Its hypotheses specify exact right steps m,f,f^-1, m*m=1, f*f!=1,
connectedness, cubicity, girth six, and the actual two source pairs.
Vertex transitivity and matching properties are derived there.

Both final sources were checked locally and independently rechecked:
exit 0, no warnings. Axioms: propext, Classical.choice, Quot.sound.
The exact local import closure is included, with no sorry, admit,
native_decide or custom axiom outside comments/strings. Kernel axiom
output is the decisive proof evidence. These are research artifacts;
no official OMA exact-target checker acceptance is claimed.

Scope: the three-pair minimum-cycle class is not covered by this theorem.
Higher girths and degrees remain outside its signature. The full Gillibert
conjecture remains open; this result is not a complete catalogue solution.

Environment: Lean 4.33.1;
Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Compile the local modules in manifest order with their folder on LEAN_PATH;
adapt the preserved runner paths to your checkout. The independent root
rechecks use the same environment and compiled dependencies, not a clean
rebuild of the entire import closure in a separate installation.

Conjecture credited to @Gillibert:
https://lefttosolve.com/p/gillibert-geodesic-deletion
