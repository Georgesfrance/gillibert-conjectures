# Cubic Geodesic Deletion: research artifact

Georges Gillibert (@Georgesfrance), assisted by Codex.
No mathematical novelty claim. Full catalogue conjecture remains open.

Exact theorem: GillibertGeodesicDeletion.hasGeodesicDeletion_of_cubic_nontrivial_vertex_stabilizer.
Scope: all finite connected cubic vertex-transitive simple graphs admitting
an automorphism that fixes one vertex and moves another; no girth restriction.
Conclusion: deleting the entire vertex support of any shortest path leaves
a connected nonempty induced graph (see HasGeodesicDeletion in the sources).

The root local Lean 4.33.1 check terminated with exit code 0. Its printed
axioms are propext, Classical.choice, Quot.sound. An independent rerun also
printed the same axioms and EXIT0, as confirmed by its supervising agent;
its log is included. Included sources are
the transitive local import closure; Mathlib is an external dependency.
No fresh compilation is performed by the archive generator.

The shell runner records the local environment paths. To reproduce elsewhere,
use Lean 4.33.1 and the matching Mathlib checkout, replace the absolute paths,
and compile local modules in manifest order before the root. Mathlib revision:
0df444a360eaa60ab8c11dca51a86af692955474 (lake manifest and checkout HEAD agree).
A clean build of this archive elsewhere has not yet been performed.

This archive is not an exact-target OMA proof file and must not be submitted
as a solution of the full conjecture. It contains no lease capabilities,
credentials, .olean artifacts, or unverified Cayley-reduction draft.
