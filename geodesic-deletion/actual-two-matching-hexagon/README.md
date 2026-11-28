# Geodesic Deletion from an actual two-matching hexagon

Georges Gillibert (@Georgesfrance), assisted by Codex. No novelty claim.
The full catalogue conjecture remains OPEN.

Let H be a finite group and G a connected simple cubic graph on H, with
exact adjacency v=u*m OR v=u*f OR v=u*f^-1. Assume m*m=1 and f*f!=1.
If G has an ACTUAL simple cycle of length six containing exactly two
matching steps (successive vertices v=u*m), then deleting the ENTIRE
support of ANY shortest path leaves a connected NONEMPTY induced graph.
Endpoints and singleton paths are included. No girth premise is required.

Exact theorem:
`GillibertGeodesicDeletion.hasGeodesicDeletion_of_actual_two_matching_hexagon`
in [TwoMatchingActualHexagonDeletion.lean](lean/TwoMatchingActualHexagonDeletion.lean).

The cycle is an actual G.Walk with IsCycle and length=6. The matching-step
count is defined from its actual consecutive vertices. No signed word,
relator, run split, automorphism, transitivity or kernel premise is supplied.
The proof extracts three letter codes and no backtracking from the cycle,
classifies the finite words by kernel decide (not native_decide), rotates
at a matching step and telescopes the actual edge ratios. The factor runs
have lengths 1+3 or 2+2. The former forces f^8=1 and reduces to the latter's
normalized-square relation. The independently proved normalized-square
deletion family then applies.

Six new/bridge sources were independently rechecked: terminal session37411
exit0, no warnings. Final axioms: propext, Classical.choice, Quot.sound.
The entire local import closure is included; no sorry, admit, native_decide
or custom axioms occur in proof code. Checks use the same compiled
dependencies, not a fresh installation. Lean4.33.1 and
Mathlib0df444a360eaa60ab8c11dca51a86af692955474.

Compile local sources in manifest order with the lean directory on
LEAN_PATH; preserved runners describe the original environment.

SCOPE: this does not cover arbitrary cubic vertex-transitive graphs,
all hexagons, or all Cayley graphs. Hexagons with zero, one or three
matching steps are not classified by this theorem. No official exact-target
OMA acceptance is claimed. Conjecture credited to @Gillibert:
https://lefttosolve.com/p/gillibert-geodesic-deletion
