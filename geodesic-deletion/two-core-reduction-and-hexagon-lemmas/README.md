# Geodesic Deletion: conditional reduction and hexagon lemmas

Georges Gillibert (@Georgesfrance), assisted by Codex. No novelty claim.
**The full conjecture is OPEN. This is not an OMA solution submission.**

The full finite connected vertex-transitive problem (at least three vertices)
is reduced in Lean to TWO OPEN hypotheses:

1. Geodesic deletion for graphs of degree at least four.
2. Geodesic deletion for cubic graphs of even girth with FREE action of
   their FULL automorphism group (an automorphism fixing one vertex is identity).

The theorem geodesicDeletion_of_high_degree_and_free_cubic_cases assumes both
statements; it does not prove either. Degree two and the other cubic cases
are discharged by imported theorems. Definitions and exact hypotheses are
in the original Lean sources, with the entire local import closure included.

The additional hexagon lemmas prove a group identity, a genuine six-cycle
from explicit edges and nonbacktracking conditions, and restrictions on
alternating involution labels under an explicit common-matching-neighbour
hypothesis. They do NOT yet prove all two-pair cubic graphs satisfy GD.
In particular, extracting those premises from the complete residual class
and the oriented generator case remain separate obligations.

All listed root checks terminated exit0 locally, as confirmed by their
supervising agents. Printed axioms are subsets of propext, Classical.choice,
Quot.sound. One style warning in the conditional-reduction check is preserved.
This batch has not been rebuilt independently or accepted by the OMA checker.

Environment: Lean4.33.1, Mathlib0df444a360eaa60ab8c11dca51a86af692955474.
Use the manifest compile order for local modules and adjust environment paths.
No binaries or credentials are included. Conjecture credited to @Gillibert:
https://lefttosolve.com/p/gillibert-geodesic-deletion
