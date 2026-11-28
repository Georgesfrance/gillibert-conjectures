# Fair traversal for the odd balanced Gaussian norm family

Georges Gillibert (@Georgesfrance), assisted by Codex.
Conjecture by Luc Gillibert. No novelty claim.

For every odd integer K >= 3, put n=(K^2+1)/2. This proves Fair for the
actual generalized Petersen graph GP(n,K), with 2n vertices: the outer
unit-step cycle, inner K-step cycle and spokes joining equal labels.
The conclusion is a nonempty finite indexed family of Hamiltonian paths
covering every actual edge the same positive integer number of times.

The exact theorem is `GillibertFairTraversal.fair_balanced_gaussian_odd`,
in [FairBalancedGaussianOddFairness.lean](lean/FairBalancedGaussianOddFairness.lean).
Only Odd K and K>=3 are premises. No Hamiltonian path, edge profile,
partition, orbit witness or Fair premise is supplied by the caller.
This covers both K=4T-1 and K=4T+1 branches with T>0. It does not cover
arbitrary moduli admitting a square root of -1, or the full catalogue.

## Construction and verification

Both branches construct a real Hamiltonian path containing every spoke.
A separate LOW path uses one spoke. The norm identity K^2=-1 modulo n
supplies actual shift and layer-scaling graph automorphisms. Exact finite
mixing and averaging give equal positive coverage of every edge.

The final theorem uses exactly `propext`, `Classical.choice`, `Quot.sound`.
The proof closure has no sorry, admit, custom axiom or native_decide.
Historical SOURCE ONLY comments remain in frozen source bytes; the later
audit records establish their verified status.

The pinned environment is Lean 4.33.1, commit
819816b2e0a3bf405af45ae5c7af2491d8f5bee6, and Mathlib
0df444a360eaa60ab8c11dca51a86af692955474. The final modular audit covers
63 local modules: 62 checked cached modules and one newly compiled final
module. An additional AuditType checks the theorem type and axioms.
An independent parent review checks all 63 sources, logs and objects.

One earlier intermediate module and its AuditType compiled successfully
in WSL, but its Python postvalidation failed on memory allocation.
Identical artifacts were subsequently validated under Windows; the
included ledger preserves the WSL failure and separate successful
validation, with exact before/after hashes. No Lean result was replaced.

The archive contains the local proof sources, logs, final audit records,
original and portable manifests, and intermediate provenance records.
[run-fresh.sh](evidence/run-fresh.sh) rebuilds all 63 modules from source
using the pinned compiler and compatible external Mathlib/package/core
caches supplied by the user. This runner is supplied for reproduction;
the recorded final audit used checked modular cache reuse.
Providing matching external compiler/cache pins is a user prerequisite;
the fresh runner does not independently authenticate external caches.
The preparation directory is a flat staging area. The publisher maps
proofs into lean/ and records into evidence/; the links and fresh runner
above refer to that final archive layout.

This is a research-family archive, not an official full-target solution.
Problem: https://lefttosolve.com/p/gillibert-fair-traversal
