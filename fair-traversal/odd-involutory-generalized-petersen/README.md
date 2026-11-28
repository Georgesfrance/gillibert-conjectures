# Fair for every odd involutory generalized Petersen graph

Georges Gillibert (@Georgesfrance), assisted by Codex. No novelty claim.
**Full Fair Traversal remains OPEN. This proves a parameter family.**

For EVERY odd n>=3 and EVERY natural k with k^2 congruent to1 modulo n,
the actual generalized Petersen graph GP(n,k) is Fair. There is no upper
bound on k; the graph uses its residue modulo n. Vertices are u_i,v_i,
i in Z/nZ. Edges are u_i-u_(i+1), v_i-v_(i+k), and u_i-v_i.
The graph has 2n vertices. No Hamiltonian path, coverage profile,
averaging group, or Fair base graph is an extra premise.

Exact theorem:
`GillibertFairTraversal.GeneralizedPetersen.fair_odd_generalized_petersen_of_square_one`
in [FairOddGeneralizedPetersenFairness.lean](lean/FairOddGeneralizedPetersenFairness.lean).

The proof derives the coprime odd factors
r=gcd(n,k-1), s=gcd(n,k+1), with r*s=n and CRT(k)=(1,-1).
In CRT coordinates, outer edges step(+1,+1), inner edges(+1,-1).
For r=2q+3, the triple residue band {-1,0,1} is a real6s-cycle,
and every band {2j+2,2j+3} is a real4s-cycle. Their coordinate maps
are proved bijective. Cutting one outer edge in each band and adding
the actual outer gaps produces a Hamiltonian Walk on ALL vertices.
The exact HIGH count is (r-1)*s spokes, derived by finite edge-index
bijections and actual walk-edge counts. No desired profile is assumed.

A generic LOW Hamiltonian path follows the whole outer ring, crosses
one spoke, then follows the whole inner ring. The step is proved to be
a unit. Its exact one-spoke count is transported through the real CRT
graph isomorphism. The r=1 case is reduced to GP(n,1) by an identity
graph isomorphism exchanging the signed inner directions; that prism
is handled using the band parameters r=n, s=1.

Translations and a layer swap reflecting the second CRT coordinate
are actual graph automorphisms. Their finite subgroup preserving the layer partition
acts transitively on the n spokes and on the 2n remaining edges.
In this r>=3 representation, use natural multiplicities
r*s-3s+1=2q*s+1 for LOW and 2r*s-4 for HIGH,
then average over this actual group. Every edge has the same positive
integer coverage. All paths, profiles, edge classes, group actions and
the final natural indexed family are instantiated inside Lean.

Verification: all41 local proof modules were rebuilt from copied exact
source bytes in an isolated directory. Source hashes match the live
worktree. The archive includes the dependency order, logs, environment,
the final theorem type, axioms and reproduction runner. Final axioms
exactly propext, Classical.choice, Quot.sound. No sorry, admit, custom
axiom or native_decide in the archived local proofs.
Lean4.33.1; Mathlib0df444a360eaa60ab8c11dca51a86af692955474.
Adapt the runner's local environment paths when reproducing elsewhere.

The [readable ordinary proof](evidence/ODD-INVOLUTORY-GP-HIGH-FAIR-PROOF.txt)
and its independent mathematical review are included. Its separate prism construction uses every spoke; the
formal proof can instead use the same band construction with s=1.
The finite Python replay is supplementary; the theorem is established
by the general Lean proof and the isolated rebuild.

The odd case k^2=-1, arbitrary generalized Petersen parameters, and
arbitrary vertex-transitive graphs are outside this theorem. The even
ring-length square-congruence archive is separate. This research archive
is not an official full-target OMA submission or acceptance.
Original conjecture credited to @Gillibert:
https://lefttosolve.com/p/gillibert-fair-traversal
