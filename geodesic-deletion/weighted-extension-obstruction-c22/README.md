# A weighted extension fails on 22 vertices

Georges Gillibert (@Georgesfrance), assisted by Codex. No novelty claim.

**This is NOT a counterexample to catalogue Geodesic Deletion or to Fair
Traversal.** The full ordinary Geodesic Deletion proof is by @amcolex;
our separate audit records its independent local verification. Fair remains
open. This archive tests an auxiliary weighted approach to Fair.

The graph is Cay(Z/22Z,{+/-1,+/-3}). Give the +/-1 edges length 1 and
the +/-3 edges length 3. The actual path 0,1,2,5,6,7 has cost 7 and is
shortest among ALL graph walks from 0 to 7. Its endpoint-inclusive induced
complement is disconnected: {3,4} is separated from {8,...,21}.

The precise checked theorem is
`GillibertWeightedCounterexample.connected_vertex_transitive_positive_weighted_geodesic_deletion_counterexample`
in [WeightedC22Counterexample.lean](lean/WeightedC22Counterexample.lean).

It proves actual graph connectedness and vertex transitivity via graph
automorphisms, positive symmetric natural costs invariant under rotations,
an actual simple Walk of cost 7, minimality against EVERY Walk with the same
endpoints, and disconnectedness of the actual induced complement.
Minimality uses the potential min(v,22-v): a finite local edge inequality
is checked by kernel decide, then extended to all walks by induction.

The source passed two local kernel checks, each terminal exit 0 with no
warnings. Final axioms are exactly `propext`, `Classical.choice`, `Quot.sound`.
There is no sorry, admit, custom axiom or native_decide in the proof.
SHA256: 29e08b722a1c9875818cf26ce793a97817279ac3f15327ae7ef6cc812db518df.
Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

Limits: the path is not shortest in ordinary edge count (5 edges versus
ordinary distance 3). The weighted minimum has ties; uniqueness, a
fewest-edge tie-breaking property, and perturbation robustness are not
claimed. Invariance under the FULL automorphism group has an additional
ordinary proof using different square counts for the two edge types, but
is NOT part of this Lean theorem. Rotation invariance IS checked.

Source, both logs, audit readouts, and environment-specific check scripts
are included. No official catalogue-target acceptance is claimed for this
auxiliary research archive. The original conjecture concerns unweighted
shortest paths: https://lefttosolve.com/p/gillibert-geodesic-deletion
