import BipartiteHalfSquareBasics

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- A genuine route of length at most two between distinct left vertices
provides the actual common right neighbour required by the half-square. -/
theorem left_half_square_adj_of_short_left_route
    {A B : Type*} (G : SimpleGraph (A ⊕ B))
    (hAA : ∀ a a', ¬ G.Adj (Sum.inl a) (Sum.inl a'))
    {a a' : A} (q : G.Walk (Sum.inl a) (Sum.inl a'))
    (hq : q.length ≤ 2) (hne : a ≠ a') :
    (leftBipartiteHalfSquare G).Adj a a' := by
  cases q with
  | nil => exact (hne rfl).elim
  | @cons _ w _ h1 q1 =>
    cases w with
    | inl c => exact (hAA a c h1).elim
    | inr b =>
      cases q1 with
      | @cons _ z _ h2 q2 =>
        cases q2 with
        | nil => exact ⟨hne,b,h1,h2.symm⟩
        | cons h3 q3 => simp only [Walk.length_cons] at hq; omega

theorem left_half_square_adj_of_dist_le_two
    {A B : Type*} (G : SimpleGraph (A ⊕ B))
    (hAA : ∀ a a', ¬ G.Adj (Sum.inl a) (Sum.inl a'))
    {a a' : A} (hr : G.Reachable (Sum.inl a) (Sum.inl a'))
    (hd : G.dist (Sum.inl a) (Sum.inl a') ≤ 2) (hne : a ≠ a') :
    (leftBipartiteHalfSquare G).Adj a a' := by
  obtain ⟨q,hq⟩ := hr.exists_walk_length_eq_dist
  exact left_half_square_adj_of_short_left_route G hAA q (by rw [hq]; exact hd) hne

#print axioms left_half_square_adj_of_short_left_route
#print axioms left_half_square_adj_of_dist_le_two
end GillibertGeodesicDeletion
