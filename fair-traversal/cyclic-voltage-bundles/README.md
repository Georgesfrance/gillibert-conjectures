# Fair closure for cyclic voltage bundles

Georges Gillibert (@Georgesfrance), assisted by Codex. No novelty claim.
**Full Fair Traversal remains OPEN. This is a closure theorem with an
explicit Fair BASE premise, not a solution of the catalogue conjecture.**

Let H be a finite simple delta-regular Fair graph on n>=2 vertices, and
p>=3 ANY integer, not necessarily prime. Replace every vertex by a cycle
C_p. For every oriented base edge uv choose alpha_uv in Z/pZ with
alpha_vu=-alpha_uv. Connect (u,i) to (v,i+alpha_uv). Then this actual
cyclic voltage bundle is Fair. No transitivity of H or the bundle is
needed. No Hamilton path or desired coverage profile is an extra premise.

Exact checked theorem:
`GillibertFairTraversal.CyclicVoltage.fair_cyclic_voltage_bundle`
in [FairCyclicVoltageFairness.lean](lean/FairCyclicVoltageFairness.lean).

The theorem constructs actual LOW and HIGH Hamiltonian Walks from the
actual paths extracted from Fair(H). LOW covers each fibre before moving
to the next; HIGH traverses the lifted base path in alternating sheets.
Both consecutive adjacencies and complete vertex coverage are proved.
Voltages are trivialized only along each chosen path; the whole graph
is not assumed to be a Cartesian product.

For r base paths covering each edge k times, the number t of endpoint
occurrences at each vertex is DERIVED: delta*k+t=2r and t(n-1)=delta*k.
Use both orientations and every cyclic deck rotation. Exact cover counts:

| Family | External edge | Vertical edge |
|---|---:|---:|
| LOW | 2k | 2r(p-1) |
| HIGH | 2pk | (p-1)t |

The positive NATURAL integers A=2r(p-1)-2k and B=2pk-(p-1)t are derived
from regularity and actual family counts. Taking B copies of LOW and A
copies of HIGH gives equal positive coverage on EVERY actual edge.
Composite and even p are included; reversing base paths handles endpoint
parity. The actual edge classes, their sizes p, deck automorphisms,
transitivity, and the passage from seed-edge counts to coverage are all
proved, rather than supplied as target profiles.

Verification: local final check AND an isolated rebuild of all31 local
modules from copied exact source bytes, including the common Fair and
averaging infrastructure. The isolated LEAN_PATH prioritizes that snapshot;
all local dependencies were rebuilt, not reused from the research folder.
Final axioms exactly `propext`, `Classical.choice`, `Quot.sound`.
No sorry, admit, custom axiom or native_decide in the archived local proofs.
Lean4.33.1, Mathlib0df444a360eaa60ab8c11dca51a86af692955474.
The audit manifest records compile order and source hashes; all module
logs, environment and the final axiom log are included. The check runner
is environment-specific; adapt its paths when reproducing the archive.
The final check is clean. Four inherited style warnings in two older
shared modules are retained in the dependency logs; there are no errors.

The readable ordinary proof and construction checker are included. The
checker tests actual LOW/HIGH paths and exact counts on small boundary
cases with odd/even fibres and a degree-one base. It is supplementary;
the general conclusion is established by Lean, not those finite tests.

Relation to prior work: this extends the ordinary Cartesian-product snake
argument in @lucasfreund2-cmd structural-results.md section6 at immutable
commit895effb095a9e76d19ba4c4d76c7ebfe64263462. No bibliographic priority
is asserted. The broader arbitrary-Fair-fibre bundle argument and the
Heisenberg group instantiations in our research notes are NOT separately
formalized by this archive. In particular, it does not prove Fair for
arbitrary p-groups, Cayley graphs, or vertex-transitive graphs.

This research archive is not an official full-target OMA submission or
acceptance. Original conjecture credited to @Gillibert:
https://lefttosolve.com/p/gillibert-fair-traversal
