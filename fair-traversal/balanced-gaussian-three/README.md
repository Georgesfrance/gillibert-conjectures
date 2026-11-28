# Fair traversal for the balanced Gaussian K=4T-1 family

Georges Gillibert (@Georgesfrance), assisted by Codex.
Conjecture by Luc Gillibert. No novelty claim.

For every positive integer T, put k=4T-1 and n=(k^2+1)/2.
This proves Fair for the actual generalized Petersen graph GP(n,k).
Vertices are (false,x),(true,x), x in Z/nZ. Edges are the outer
unit-step cycle, inner k-step cycle, and spokes joining equal x.
The graph has 2n vertices. The conclusion is a nonempty finite family
of Hamiltonian paths, with repetitions allowed, covering every actual
edge the same positive integer number of times.

The exact theorem is
`GillibertFairTraversal.BalancedGaussian.fair_balanced_gaussian_three`,
in [FairBalancedGaussianThreeFairness.lean](lean/FairBalancedGaussianThreeFairness.lean).
The graph is defined in
[FairGeneralizedPetersenGraph.lean](lean/FairGeneralizedPetersenGraph.lean).
No Hamiltonian path, coverage profile, orbit witness or Fair premise is
supplied by the caller. This is an explicit family, not the full catalogue
statement, not all odd square roots of -1, and not the K=4T+1 branch.

## Proof

An explicit index partition and ordered cycle construction produce a
Hamiltonian HIGH path containing every spoke. A separate actual LOW
path uses exactly one spoke. The norm identity gives k^2=-1 modulo n,
so actual shift and layer-scaling automorphisms act transitively on
the spokes and on the union of both rims. The two paths have spoke
counts n and1, on classes of sizes n and2n. Positive natural mixing
and averaging under this actual finite automorphism group yields the
required equal coverage. All paths, classes and group actions are
constructed in the archived sources.

## Verification

The final theorem uses exactly `propext`, `Classical.choice`, `Quot.sound`.
There is no sorry, admit, custom axiom or native_decide in the local
proof closure. Historical SOURCE ONLY comments remain in frozen bytes;
the subsequent audit records determine their actual verified status.

Lean4.33.1 commit819816b2e0a3bf405af45ae5c7af2491d8f5bee6 and
Mathlib0df444a360eaa60ab8c11dca51a86af692955474 were used. The final
isolated audit covers46 local modules:43 were reused after exact-source,
transitive-import, object, log and environment checks;3 were compiled
in the final build. An additional audit module checked the theorem type
and axioms. The independent parent review passed all46 modules.

The archive contains every local source, module log, final audit log,
original manifest, validation and parent review. The normalized portable
manifest preserves all source hashes. [run-fresh.sh](evidence/run-fresh.sh)
rebuilds all46 local modules from source using the pinned compiler and
external compatible Mathlib/package/core cache paths supplied by the user.
This fresh runner is supplied for reproduction; the recorded successful
audit used the checked modular cache reuse described above.

This research-family package is not an official full-target submission.
Original problem: https://lefttosolve.com/p/gillibert-fair-traversal
