# Fair traversal for cyclic two-choice graphs

Georges Gillibert (@Georgesfrance), assisted by Codex.
Conjecture by Luc Gillibert. No novelty claim.

This proves an explicit graph family. The full Fair Traversal catalogue
statement remains open in this research; no reduction of all finite
connected vertex-transitive graphs to this family is claimed.

For integers c>=3 and mu>=2, choose alpha_i,beta_i in Z/muZ for each
i in Z/cZ, with every beta_i-alpha_i a unit. The vertices are L_i(x)
and R_i(x). Join R_(i-1)(x) to L_i(x), and join L_i(x) to both
R_i(x+alpha_i) and R_i(x+beta_i). This is the actual finite simple graph
in the theorem, with 2*c*mu vertices. Vertex transitivity is not an
additional premise.

The exact theorem is
`GillibertFairTraversal.CyclicTwoChoice.fair_cyclic_two_choice`, in
[FairCyclicTwoChoiceFairness.lean](lean/FairCyclicTwoChoiceFairness.lean).
The graph is defined in
[FairCyclicTwoChoiceGraph.lean](lean/FairCyclicTwoChoiceGraph.lean).
The conclusion is exactly the catalogue Fair property: a nonempty finite
family of Hamiltonian paths, allowing repetitions, with the same positive
integer coverage on every actual edge. No Hamiltonian path, coverage
profile, orbit partition, convex-mixture witness or Fair base graph is
assumed as input.

## Construction

Actual HIGH paths contain every matching edge. Choosing their fixed rim
colours in all sign patterns gives strict orthants for the rim-count
differences. A proved rational-convex argument yields natural repetitions
balancing the two rim colours in every block. Another actual family of
2c LOW paths has matching-class count 2(c-1) and each rim-class count
c(2mu-1). Positive natural mixing balances all 3c edge classes. Actual
phase translations are automorphisms transitive on each class; averaging
the weighted paths gives equal positive coverage of every actual edge.
The formal equal-profile adapter repeats weights by mu as well to remove
any divisibility obligation.

## Verification

The final theorem uses exactly `propext`, `Classical.choice`, `Quot.sound`.
There is no sorry, admit, custom axiom or native_decide in the archived
local proof code. Historical SOURCE ONLY comments are preserved in the
frozen, subsequently checked source bytes; the audit records identify
the exact verified files.

Lean4.33.1 commit819816b2e0a3bf405af45ae5c7af2491d8f5bee6 and
Mathlib0df444a360eaa60ab8c11dca51a86af692955474 were used. The final
isolated build covers60 local modules:58 previously compiled modules
were reused only after matching source, transitive-import closure,
compiled-object, log and compiler/package hashes; the remaining2 were
compiled in the final build. The module path excludes the original
project module cache. A separate final module checked the exact type
and axioms; an independent parent artifact review checked all60 sources,
module logs, compiled objects, import order and cache provenance.

The archive includes all60 Lean sources, individual logs, the final
type/axiom log, original stage manifest, validation and parent review.
The portable source manifest is a normalized copy with the same hashes.
[run-fresh.sh](evidence/run-fresh.sh) rebuilds ALL60 modules from source
without reusing local compiled objects; provide the pinned compiler and
compatible external Mathlib/package/core cache paths as explained there.
A readable French proof is included as
[LaTeX source](evidence/Preuve-Parcours-Equitable-Anneau.tex).

This is research-family documentation, not an official full-target OMA
submission or acceptance. It is not closure under arbitrary ordinary
cyclic covers. The other graph families and conjectures have separate
proofs and audits.

Original problem: https://lefttosolve.com/p/gillibert-fair-traversal
