# Strong products and prime-square order in Gillibert’s Fair Traversal conjecture

Georges Gillibert (@Georgesfrance), with assistance from OpenAI Codex.

A finite graph is *fair* if it admits a nonempty finite multiset of Hamiltonian paths in which every edge occurs with the same positive multiplicity. The [Lean definition](lean/TruncationReduction.lean) matches the conclusion of [Luc Gillibert’s catalogue problem](https://lefttosolve.com/p/gillibert-fair-traversal). The following results settle special cases. The general conjecture remains open.

## Strong products

In the strong product, a step may change either coordinate along an edge, or both coordinates along edges simultaneously. The proofs count the uses of each individual edge, including each diagonal.

| Assumptions | Lean theorem |
| --- | --- |
| Two finite regular fair factors of equal degree, with arbitrary orders | [StrongSnake.fair_strong_equal_degree](lean/FairStrongEqualDegree.lean) |
| A finite regular fair graph multiplied by itself | [StrongSnake.fair_strong_square](lean/FairStrongSquare.lean) |
| Any finite number of finite regular fair factors, each of odd order, with arbitrary degrees | [StrongSnake.FiniteProduct.fair_odd](lean/FairStrongOddFiniteProduct.lean) |
| Two regular fair factors of orders x+1 and y+1, both at least 2, and degrees d and e. Put L=xy+x+y and T=d+e+de. Assume xT ≤ Ld and yT ≤ Le. | [StrongSnake.Rectangular.fair_rectangular](lean/FairStrongRectangularAssembly.lean) |

Each conclusion is fairness of the strong product. The factors can already have several edge orbits. Vertex transitivity is unnecessary for these closure theorems. The construction orders the vertices of each factor along a Hamiltonian path and traverses the resulting grid. Four choices of traversal give explicit counts on horizontal, vertical and diagonal edges. For odd orders a second construction uses permutations sending every vertex to a neighbor. The proof combines the counts with ordinary Cartesian traversals using integer weights.

## Prime-square order

For every prime p, every finite connected vertex-transitive simple graph on p² vertices is fair. [PrimeSquare.fair_prime_square_order](lean/FairPrimeSquareOrder.lean)

The Lean theorem takes the intrinsic catalogue hypotheses. A transitive Sylow p-subgroup has a central element with orbits of size p. Adjoining an element moving a vertex outside its central orbit produces a transitive abelian subgroup. The conclusion follows from fairness under a transitive abelian action. This part formalizes a consequence of the abelian Cayley case. On the public Fair Traversal board, @lucasfreund2-cmd announced the abelian case in note #29033. The later research note by @pmaster gives a written proof for that case and further classes. [Earlier work by @pmaster](https://github.com/pmaster/math-notes/tree/e78d2222a14683c2e82893832f006c41f81e1b92/notes/fair-hamiltonian-paths)

## Verification

The declarations above are in the namespace `GillibertFairTraversal`. Lean 4.33.1 reports only `propext`, `Classical.choice` and `Quot.sound`. [Audit declarations](Audit.lean) · [Kernel axiom report](axioms.txt)

Use a built Mathlib checkout at commit `0df444a360eaa60ab8c11dca51a86af692955474`. In the checkout, run `lake env python /absolute/path/to/this/archive/verify.py`. The script builds the archived sources in a temporary directory against that Mathlib environment and checks the axioms of each result.
