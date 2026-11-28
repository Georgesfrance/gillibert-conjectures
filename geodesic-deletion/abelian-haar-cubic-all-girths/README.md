# Geodesic Deletion for ALL finite connected cubic abelian Haar graphs

Georges Gillibert (@Georgesfrance), assisted by Codex. No novelty claim.
**The full catalogue Geodesic Deletion conjecture remains OPEN.**

Let A be any finite abelian additive group and S a three-element subset.
The actual Haar graph has vertices L_a,R_b for a,b in A, and an edge
L_a--R_b exactly when a-b belongs to S. Assume this graph is connected.
Then deleting the ENTIRE support of ANY shortest path leaves a connected
NONEMPTY induced graph. Endpoints, singleton paths and all lengths are
included. There is NO girth restriction in the final theorem.

Exact final Lean theorem:
`GillibertGeodesicDeletion.hasGeodesicDeletion_abelianHaarGraph`
in [HaarAbelianAllGirthDeletion.lean](lean/HaarAbelianAllGirthDeletion.lean).
Its only graph-specific inputs are S.card=3 and connectedness of this
actual model. Finite abelian group structure and decidable equality are
explicit typeclass inputs. It does NOT take a half-square presentation,
degree-six assertion, cyclic coordinates, a favourable bypass, parity,
minimum-cycle link, or automorphism data as extra hypotheses.

The main no-four-cycle theorem is also included:
`GillibertGeodesicDeletion.hasGeodesicDeletion_abelianHaarGraph_of_girth_ge_five`
in [HaarAbelianGeodesicDeletion.lean](lean/HaarAbelianGeodesicDeletion.lean).
Its extra hypothesis is exactly ordinary girth>=5.

Proof route:
* The left half-square is DERIVED as an abelian Cayley graph. Absence of
  four-cycles makes the six nonzero ordered differences distinct, so the
  actual half-square has degree six. Its connectedness is derived from
  Haar connectedness. The previously checked abelian degree-six GD
  theorem applies to the resulting graph.
* Even geodesics project with EXACT left support to actual half-square
  geodesics. Every surviving half-square route lifts outside the original
  path; surviving right vertices attach to surviving left neighbours.
* At an odd endpoint B0, only its other two neighbours x,y can lose an
  additional half-square edge. The other triangle vertex x+y-a0 supplies
  a real bypass if it survives. If removed, shortestness forces a genuine
  half-square contact at the first left vertex a0. The actual girth
  exclusions force an affine connection triple {s0,s0+g,s0-g-g}.
* Connectedness then derives generation by g and explicit cyclic
  coordinates taking 1 to this VERY generator. The actual half-square
  contains cyclic steps1,2,3; its geodesic complement has a Hamiltonian
  cycle and remains connected after the extra edge is removed. The odd
  routes therefore lift as well. Reversal and the real negating side swap
  cover every pair of endpoint types.
* Finally, translations and side swap derive vertex transitivity. Finite
  cubicity excludes acyclicity. The previously verified cubic VT small
  girth classes discharge all cases below five, removing the girth input.

Both final source files passed local checks and independent exact-source
rechecks: terminal exit0, no warnings. Axioms of both final theorems:
propext, Classical.choice, Quot.sound. The complete local import closure
is bundled, without sorry/admit/native_decide/custom axioms outside
comments and strings. Kernel axiom output is decisive proof evidence.

SCOPE: this is a complete restricted family, not all cubic vertex-transitive
graphs, not all graphs of girth six, and not the full catalogue conjecture.
No statement that every remaining graph has an abelian Haar model is used.
No official OMA exact-target checker acceptance is claimed.

Environment: Lean4.33.1;
Mathlib0df444a360eaa60ab8c11dca51a86af692955474.
Compile local modules in manifest order with their folder on LEAN_PATH;
adapt the preserved runners to the checkout. Independent rechecks used
the same environment and compiled dependencies, not a fresh installation.

Conjecture credited to @Gillibert:
https://lefttosolve.com/p/gillibert-geodesic-deletion
