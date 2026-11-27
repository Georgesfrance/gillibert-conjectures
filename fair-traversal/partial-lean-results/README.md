# Fair Traversal: partial Lean research archive

Prepared 2026-11-28 for Georges Gillibert (@Georgesfrance).
**The full catalogue conjecture is OPEN. This is not OMA.solution or a disproof.**

The inventory records 17 compiled theorem declarations, their exact source
signatures, assumptions, printed axioms and historical check logs. Sources are
the complete transitive closure of their local imports, preserved byte-for-byte.
The roots include conditional triangle-truncation and Eulerian line-graph Fair
theorems, structural reductions, averaging criteria and C5 walk/factor helpers.
The local `Fair` definition is the exact catalogue multiset property; the
conditional theorems do not establish its assertion for every connected VT graph.

No novelty claim. The prior @lucasfreund2-cmd archive (895effb095a9e76d19ba4c4d76c7ebfe64263462)
already records ordinary abelian/Dedekind arguments and 4780 finite certificates.
Those Python certificates and the concrete 6250-vertex example are not Lean
instances in this package. The unverified old C5AdjacentMixedAbsorption is
excluded; the independently verified targeted-import Standalone is included.

## Layout and reproducibility

* `lean/`: original local module filenames, import closure only, no binaries.
* `logs/`: existing successful theorem/axiom outputs; some older logs have
  linter warnings, recorded in the inventory. They are historical evidence,
  not an assertion of a new build during packaging.
* `inventory/`: theorem inventory and local PLAN draft; the parent has published
  PLAN note61784. Public source/archive publication is not asserted here.
* `reviews/`: preserved independent-review/readout notes.
* `manifest.json`: exact SHA256 for every archived file except itself,
  dependency graph, roots, versions and explicit unresolved scope.

Lean toolchain: leanprover/lean4:v4.33.1.
Mathlib commit: 0df444a360eaa60ab8c11dca51a86af692955474.
Formal-conjectures checkout: 9097e2f90e66d2f6244209cb1c07f7120d17ec53.
Use a Lake environment providing that Mathlib checkout; add the absolute `lean/`
directory to LEAN_PATH while retaining Lake's existing paths. Compile local
dependencies in the topological order in manifest.json, then the root modules,
with Lean's --root pointing to `lean/`. No setup/download/build runs here.
The old global-Mathlib import chain exceeded even 6GB in later import-only
diagnostics. The standalone adjacent-mixed theorem compiled with targeted
imports at -j1 -M3000 and was independently rerun. Reproduction resources for
the historical full chain are a material limitation, not a new proof failure.

Printed theorem axioms are subsets of propext, Classical.choice, Quot.sound.
No sorryAx/native_decide was used for the recorded declarations. The standalone
local crossingCount has the same definition body as the older one; an old/new
bridge was not separately compiled through the memory-heavy import chain.

## Unresolved scope

Actual Euler tours and actual Hamiltonian paths/symmetry/balance assumptions
must not be dropped from conditional statements. C5 degree patterns do not
imply connectivity, conditional surgeries do not force their configurations,
and the C5 subclass does not cover the catalogue. No global positive-cycle
escape, both required C5 matching-count bounds, or arbitrary invariant-weight
Hamiltonian-path support inequality has been proved.

This package was generated locally without a Lean job, push, POST or network
publication by the packaging agent. Publishing authorization is held by the
parent; all final public source URLs remain to be assigned there.
