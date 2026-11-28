# Fair traversal for two dihedral cycles

Georges Gillibert (@Georgesfrance), assisted by Codex.
Conjecture by Luc Gillibert. No novelty claim.

For every m>=2 and A,B in Z/mZ with B-A a unit, the graph below is Fair.
This proves an explicit parameter family; full Fair Traversal remains open.

Vertices are (b,g), with b in {0,1} and g in the dihedral group D_m of
order 2m. Join (0,g) to (1,g). Within layer0 use right multiplication by
the reflections sr(0),sr(1); within layer1 use sr(A),sr(B). The graph has
4m vertices. Each layer is a real cycle of length2m, and the layers are
joined by their identity matching. No Hamiltonian path, coverage profile,
averaging action, Fair base graph or vertex-transitivity is an extra premise.

The exact theorem is
`GillibertFairTraversal.DihedralTwoCycle.fair_dihedral_two_cycle`
in [FairDihedralSixPathFairness.lean](lean/FairDihedralSixPathFairness.lean).
The actual graph is defined in
[FairDihedralTwoCycleGraph.lean](lean/FairDihedralTwoCycleGraph.lean).

The proof constructs four Hamiltonian paths using all2m matching edges,
and two Hamiltonian paths using one matching edge. Exact finite-index
counts give their profiles in the matching class and four rim classes.
A proved positive rational mixing formula is cleared to natural weights.
Actual left translations of D_m are graph automorphisms, transitive on
each of these five classes. Averaging the six weighted paths over this
finite action yields equal positive coverage on every actual edge.

## Lean verification

The final theorem uses exactly `propext`, `Classical.choice`, `Quot.sound`.
All50 local proof modules were compiled from exact copied source bytes
with Lean4.33.1 and Mathlib0df444a360eaa60ab8c11dca51a86af692955474.
The isolated module path excludes the original project module cache.
After an explicit Fintype import was added,43 unaffected modules from
the first fresh isolated build were reused only with unchanged source,
transitive-import, compiled-object, log and compiler hashes; the seven
remaining modules were compiled again. A separate final module checked
the exact theorem type and axioms. A parent review checked all source,
log and compiled-object hashes and the import order independently.

There is no sorry, admit, custom axiom or native_decide in the archived
local proof code. Style warnings are preserved in the logs. Historical
source comments saying SOURCE ONLY describe the development stage;
the verification records identify the exact checked bytes.

The archive contains all50 Lean sources, their individual logs, the final
type/axiom log, the source manifest and both validation reports.
[run-fresh.sh](evidence/run-fresh.sh) rebuilds all50 modules from source
without reusing local compiled objects. Supply the pinned compiler and
only its compatible Mathlib/package/core paths as described in that script.

This is not an official full-target OMA submission or acceptance. No
classification or transport theorem for every abstract two-cycle graph
is claimed here. Other graph families remain separate research results.
Original problem: https://lefttosolve.com/p/gillibert-fair-traversal
