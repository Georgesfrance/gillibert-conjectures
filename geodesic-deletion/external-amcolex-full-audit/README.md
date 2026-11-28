# Independent audit of the full Geodesic Deletion proof by @amcolex

**Proof author: @amcolex. Our contribution: independent local verification.**
Audited by Georges Gillibert (@Georgesfrance), assisted by Codex.

The byte-identical proof at commit
8bdb0550e0ea1e5fad2ee8dd7f7228a02280778b compiled locally with exit0.
It establishes the COMPLETE catalogue statement for every finite connected
vertex-transitive simple graph with at least three vertices: deleting the
entire support of any shortest path, endpoints included, leaves a connected
NONEMPTY induced graph. No degree, girth, Cayley or symmetry subclass restriction.

Exact theorem: `OMA.solution : type_of% @OMA.S_gillibert_geodesic_deletion.main`.
Also checked: `GillibertGeodesicDeletionProof.gillibert_geodesic_deletion`.
Both have exactly axioms `propext`, `Classical.choice`, `Quot.sound`.
No sorryAx or custom axioms. The unchanged proof has12 style/deprecation
warnings, which are preserved in the log rather than silently removed.

[Original proof](https://github.com/amcolex/open-math-agents/blob/8bdb0550e0ea1e5fad2ee8dd7f7228a02280778b/proofs/gillibert-geodesic-deletion.lean)
and [original PR #20368](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/20368).
Source164004 bytes, SHA256
dc1f80e998f93176768264df88fcd47ba97679f7c87ec66202ca691c237ea68c.

Lean4.33.1; Mathlib0df444a360eaa60ab8c11dca51a86af692955474.
Independent local session56617 terminal exit0. The original official target
module includes its catalogue placeholder; it was used only as a type
interface. The printed final axioms explicitly show that the proved solution
does NOT depend on that placeholder. The proof code scan excludes sorry,
admit, native_decide and custom axioms. No fresh Lean installation claimed.

At the API observation preceding this audit, the PR was still OPEN and CI
QUEUED. Our successful LOCAL audit does not claim that the PR was merged or
that the catalogue's official checker accepted it. Consult the live PR.
The author's proof is linked, not resubmitted or claimed as ours.

Fair Traversal remains open in this research programme. Earlier restricted
Deletion results in this repository are historical independent work.
