# Robust geodesic deletion in supergraphs of cycle cubes

Georges Gillibert (@Georgesfrance), assisted by Codex. No novelty claim.
**The full Geodesic Deletion catalogue conjecture remains OPEN.**

Let n>=7. Let G be ANY finite simple graph on the cyclic residues Z/nZ
containing every edge z--(z+1), z--(z+2), and z--(z+3).
Extra edges are allowed, and vertex transitivity is not assumed.
Equivalently, a cyclic labelling exhibits the cube of an n-cycle as a
spanning subgraph. The formal signatures use the explicit cyclic labelling.

Then the induced complement of the ENTIRE support of EVERY actual
G-geodesic has a Hamiltonian cycle. It consequently remains connected
and NONEMPTY after deletion of ANY additional single edge.
Geodesics here are shortest walks in G, including singleton walks.

Exact Lean theorems, both in
[CyclicPowerThreeRobustDeletion.lean](lean/CyclicPowerThreeRobustDeletion.lean):

* `GillibertGeodesicDeletion.cyclic_power_three_geodesic_complement_isHamiltonian`
* `GillibertGeodesicDeletion.cyclic_power_three_geodesic_complement_delete_edge_connected`

Proof: three consecutive cyclic vertices form a triangle. A geodesic
cannot contain all three, so every cyclic window of size three has a
survivor. Counting windows gives at least ceil(n/3)>=3 survivors.
Order their natural representatives. All successive gaps, including
the wrap gap, have size at most three, so each yields an actual edge of G.
The increasing enumeration embeds Mathlib's cycleGraph into the induced
complement, and equality of its length with the number of survivors
gives an actual Hamiltonian cycle. A Hamiltonian graph has no bridge,
so removing an arbitrary further edge leaves it connected and nonempty.

Root run and independent exact-source recheck both terminated EXIT0,
without warnings. Axioms of BOTH final theorems:
propext, Classical.choice, Quot.sound. No sorry, admit, native_decide or
custom axiom occurs outside comments/strings in the bundled local sources.
The kernel axiom output is the decisive proof evidence.

This is a COMPLETE RESTRICTED CLASS, not a solution for arbitrary
vertex-transitive graphs, all cubic graphs, or all abelian Haar graphs.
It is intended to close the cyclic exceptional half-square case in the
separate ongoing Haar argument. The full Haar reduction still needs its
own verified source; this theorem does not assume or assert that reduction.
No official OMA exact-target checker acceptance is claimed.

Environment: Lean4.33.1;
Mathlib0df444a360eaa60ab8c11dca51a86af692955474.
The exact local import closure and compile order are in manifest.json.
Put the source folder on LEAN_PATH; adapt preserved runner paths to the
local checkout. Independent rechecks used the same environment and
compiled dependencies, not a fresh installation rebuild.

Conjecture credited to @Gillibert:
https://lefttosolve.com/p/gillibert-geodesic-deletion
