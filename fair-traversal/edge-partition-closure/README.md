# Fair closure under spanning edge partitions

Georges Gillibert (@Georgesfrance), assisted by Codex. No novelty claim.
**Full Fair Traversal remains OPEN.**

Three checked theorems in namespace `GillibertFairTraversal`:

- `fair_of_edge_disjoint_union`, in [FairEdgeDisjointUnion.lean](lean/FairEdgeDisjointUnion.lean):
  if the actual edges of G are partitioned into finitely many spanning
  subgraphs, each Fair, then G is Fair. All subgraphs have the SAME vertices.
  This is not a statement about disjoint vertex components.
- `fair_of_edge_transitive_hamiltonian`, in
  [EdgeTransitiveHamiltonianFairness.lean](lean/EdgeTransitiveHamiltonianFairness.lean):
  an actual Hamilton path, n>=2, and a finite actual automorphism action
  transitive on actual edges imply Fair, by translating the path.
- `fair_of_edge_transitive_traceable_partition`, in the same file:
  combines these when each member of the actual spanning edge partition
  has its own specified edge-transitive action and actual Hamilton path.

These are sufficient conditions. No missing Hamilton paths, group actions,
partition identities, or balance assumptions are manufactured. The first
proof repeats the jth actual Fair family product_{i!=j} k_i times, maps its
actual Walks through identity inclusions into G, and obtains the positive
common cover count product_i k_i. The other proofs average actual paths.

Both new sources passed local and independent kernel checks, with terminal
exit0, no warnings, and exactly propext, Classical.choice, Quot.sound.
No sorry, custom axiom or native_decide. Lean4.33.1;
Mathlib0df444a360eaa60ab8c11dca51a86af692955474. Source closure, checked
logs and readouts are included. Runners are environment-specific.

An ordinary consequence guides further research: for a primitive
vertex-transitive action, every nonempty spanning edge-orbit graph is
connected. If each such graph is traceable, these checked assembly lemmas
give Fair. Thus a primitive Fair counterexample would also supply a
connected edge-transitive nontraceable graph, contradicting the Lovasz
Hamilton-path conjecture. The construction of the orbit graphs and the
primitive-action deduction themselves are NOT formalized in these files.
No general traceability theorem is assumed proved.

The averaging idea is a direct corollary of the prior ordinary orbital
criterion in @lucasfreund2-cmd structural-results.md section2 at immutable
commit895effb095a9e76d19ba4c4d76c7ebfe64263462; no priority claim.
No official full-target OMA acceptance is asserted for this research archive.
Original conjecture: https://lefttosolve.com/p/gillibert-fair-traversal
