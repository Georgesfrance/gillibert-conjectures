import SinglePairEvenCayleyInvolutions

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- The evaluation Cayley presentation has exactly the original degree
many generators; this is an actual finite cardinal equality. -/
theorem free_cayley_generator_cardinality
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (hfree : ∀ (φ : G ≃g G) (u : V), φ u = u → ∀ x, φ x = x)
    (u : V) :
    Nat.card {φ : G ≃g G | G.Adj u (φ u)} = G.degree u := by
  classical
  let e := free_transitive_action_cayley_iso G hVT hfree u
  let ev : {φ : G ≃g G | G.Adj u (φ u)} → G.neighborSet u :=
    fun φ => ⟨φ.val u, φ.property⟩
  have hinj : Function.Injective ev := by
    intro φ ψ h
    apply Subtype.ext
    apply e.injective
    change φ.val u = ψ.val u
    exact congrArg Subtype.val h
  have hsurj : Function.Surjective ev := by
    intro y
    obtain ⟨φ,hφ⟩ := hVT u y.val
    refine ⟨⟨φ, ?_⟩, ?_⟩
    · change G.Adj u (φ u)
      rw [hφ]
      exact y.property
    · apply Subtype.ext
      exact hφ
  let eqv := Equiv.ofBijective ev ⟨hinj,hsurj⟩
  rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]

theorem single_pair_even_counterexample_has_three_cayley_generators
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hreg : ∀ x, G.degree x = 3)
    (r : ℕ) (hr : 2 ≤ r) (hgirth : G.girth = 2*r)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (hSingle : HasSingleMinimumCyclePair G) (hbad : ¬ HasGeodesicDeletion G)
    (u : V) :
    Nat.card {φ : G ≃g G | G.Adj u (φ u)} = 3 := by
  exact (free_cayley_generator_cardinality G hVT
    (single_pair_even_counterexample_has_free_automorphism_action
      G hG hreg r hr hgirth hVT hSingle hbad) u).trans (hreg u)

#print axioms free_cayley_generator_cardinality
#print axioms single_pair_even_counterexample_has_three_cayley_generators
end GillibertGeodesicDeletion
