# An infinite family for Luc Gillibert’s Fair Traversal conjecture

Georges Gillibert (@Georgesfrance), assisted by Codex.

For every natural N and j, take m = 6N + 3. The paired quaternion graph has 48m vertices and is connected and vertex-transitive. It has a nonempty multiset of Hamiltonian paths using every edge the same positive number of times. It admits no Cayley presentation on a Dedekind group and no Cayley presentation with a conjugation-invariant generating set on any group. The orders grow strictly with N.

[Main Lean theorem and both exclusions](lean/FairQuaternionSquareObstruction.lean) · [Graph definition and order](lean/FairPairedPhysicalMathlib.lean) · [Explicit adjacency step](lean/FairPairedPrimeRouting.lean) · [Axiom report](axioms.txt)

The coordinates are a row in {0,1,2,3}, a height modulo 6m, and a Boolean. The three edge colours are involutions. Translations preserve each colour and act transitively. Distinct non-backtracking two-step paths from the origin have distinct endpoints. A square forced by either of the proposed Cayley presentations contradicts this property.

The comparison concerns the classes in [pmaster’s written result](https://github.com/pmaster/math-notes/tree/e78d2222a14683c2e82893832f006c41f81e1b92/notes/fair-hamiltonian-paths). Earlier structural contributions include @lucasfreund2-cmd. The full vertex-transitive conjecture remains open. This archive makes no broader priority claim.

Lean 4.33.1, Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474. In that environment add the absolute lean/ directory to LEAN_PATH and compile its modules in the order listed in manifest.json, placing each .olean beside its source. The main theorem uses propext, Classical.choice and Quot.sound.
