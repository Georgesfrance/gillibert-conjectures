import CubicNontrivialStabilizerDeletion
import FreeCayleyGeneratorCardinality

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- A cubic counterexample has free action of its full automorphism group. -/
theorem cubic_counterexample_has_free_automorphism_action
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hreg : ∀ x, G.degree x = 3)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (hbad : ¬ HasGeodesicDeletion G) :
    ∀ (φ : G ≃g G) (u : V), φ u = u → ∀ x, φ x = x := by
  intro φ u hu x
  by_contra hx
  exact hbad (hasGeodesicDeletion_of_cubic_nontrivial_vertex_stabilizer
    G hG hreg hVT φ u x hu hx)

/-- The actual Cayley presentation uses the FULL automorphism group. -/
theorem cubic_counterexample_is_cayley
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hreg : ∀ x, G.degree x = 3)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (hbad : ¬ HasGeodesicDeletion G) (u : V) :
    Nonempty ((SimpleGraph.mulCayley {φ : G ≃g G | G.Adj u (φ u)}) ≃g G) := by
  exact ⟨free_transitive_action_cayley_iso G hVT
    (cubic_counterexample_has_free_automorphism_action G hG hreg hVT hbad) u⟩

theorem cubic_counterexample_has_three_cayley_generators
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hreg : ∀ x, G.degree x = 3)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (hbad : ¬ HasGeodesicDeletion G) (u : V) :
    Nat.card {φ : G ≃g G | G.Adj u (φ u)} = 3 := by
  exact (free_cayley_generator_cardinality G hVT
    (cubic_counterexample_has_free_automorphism_action G hG hreg hVT hbad) u).trans
    (hreg u)

theorem cubic_counterexample_has_even_girth
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hreg : ∀ x, G.degree x = 3)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (hbad : ¬ HasGeodesicDeletion G) : Even G.girth := by
  rcases Nat.even_or_odd G.girth with he | ho
  · exact he
  · exact False.elim (hbad
      (hasGeodesicDeletion_of_cubic_vertex_transitive_odd_girth G hG hreg hVT ho))

#print axioms cubic_counterexample_has_free_automorphism_action
#print axioms cubic_counterexample_is_cayley
#print axioms cubic_counterexample_has_three_cayley_generators
#print axioms cubic_counterexample_has_even_girth
end GillibertGeodesicDeletion
