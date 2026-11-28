# Fair Traversal research: intrinsic general invariant local gain

Georges Gillibert (@Georgesfrance), assisted by Codex. No novelty claim.
**The full Fair Traversal catalogue conjecture remains OPEN.**

Let V be a finite nontrivial set of ports, and w a real weight on the
undirected nonloop edges of the COMPLETE graph K_V. Suppose that for every
u,v there is a permutation sending u to v and preserving every nonloop
edge weight. Equivalently, the weight-preserving permutations act transitively.
No restriction on the number of distinct real weights is imposed.

Then from EVERY prescribed start u there is an actual Hamiltonian path P
whose genuine edge-weight sum is at least D+R, where
D=sum_{v!=u} w({u,v}) and R=max(w)-min(w) over nonloop edges.
Negative weights and uniform weights are included.

Exact Lean theorem:
`GillibertFairTraversal.IntrinsicInvariantGain.exists_invariant_hamiltonian_free_gain`
in [IntrinsicInvariantFreeGain.lean](lean/IntrinsicInvariantFreeGain.lean).

The exact formal conclusion is slightly more convenient: the SAME path P
satisfies rowWeight(w,u)+w({a,b})-w({c,d})<=walkWeight(w,P) for EVERY pair
of nonloop edges {a,b},{c,d}. Taking maximizing and minimizing edges gives
D+R. The signature assumes only finite nontrivial ports, real weights,
WeightTransitive(w), and the start. It does NOT take a supplied threshold
chain, regular degrees, sorted values, coefficients, or weight expansion.
All of those are derived from the actual finite set of attained values.

Proof architecture:
1. For regular F<=J with degrees 1<=f<j, take a longest F-path containing a
   given simple F-seed as a real contiguous subwalk, with both endpoints free.
   If its length is f, both endpoints have all F-neighbours in its support.
   A fresh J-neighbour x exists by j>f. Its f F-neighbours cannot all lie
   among the f-1 old interior vertices, so a fresh F-neighbour y exists.
   Append endpoint-x-y. This is a genuine simple path INSIDE J preserving
   the seed and attaining f+1 F-edges.
2. Apply this promotion along the successive regular threshold layers.
   Each output remains inside the NEXT layer; no earlier seed edge is lost.
   Only after the final promotion to K_V is the path made Hamiltonian.
   Every proper prefix layer has at least its degree plus one path edges.
3. Enumerate actual edge values in decreasing order. Transitivity derives
   regularity and strict degree growth of the threshold graphs. Their
   positive value increments give an exact indicator expansion of weights.
   The simultaneous prefix surpluses telescope to the full weight range.
4. A weight-preserving permutation moves the final start to the requested
   port. Endpoints need not remain fixed during seed promotion.

All seven principal new modules passed local checks and independent
exact-source rechecks with exit0 and no warnings. Final theorem axioms:
propext, Classical.choice, Quot.sound. The exact local import closure is
bundled, with no sorry/admit/native_decide/custom axiom outside comments
and strings. Kernel axiom output is the decisive proof evidence.

SCOPE: this is a LOCAL WEIGHTED COMPLETE-GRAPH theorem. The paths use all
edges of K_V as available edges. It does not produce a Hamiltonian path
inside an arbitrary sparse vertex-transitive graph, and does not itself
produce the finite fair multiset in Gillibert's catalogue statement.
The global clique-truncation charging argument and rational multiset
assembly remain separate work; a base Hamiltonian path remains a real
hypothesis in that restricted application. No general Fair solution or
official OMA exact-target checker acceptance is claimed.

Environment: Lean4.33.1;
Mathlib0df444a360eaa60ab8c11dca51a86af692955474.
Compile the local modules in manifest order with the source folder on
LEAN_PATH; adapt preserved runners to your checkout. Independent rechecks
used the same environment and compiled dependencies, not a clean rebuild
in a separate installation.

Conjecture credited to @Gillibert:
https://lefttosolve.com/p/gillibert-fair-traversal
