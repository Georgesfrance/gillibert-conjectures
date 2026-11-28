import Mathlib

namespace GillibertGeodesicDeletion
open SimpleGraph

def MinimumCyclePair {V : Type*} (G : SimpleGraph V) (u s t : V) : Prop :=
  s ≠ t ∧ ∃ c : G.Walk u u, c.IsCycle ∧ c.length = G.girth ∧
    c.toSubgraph.neighborSet u = {s,t}

theorem minimumCyclePair_symm {V : Type*} (G : SimpleGraph V) (u s t : V) :
    MinimumCyclePair G u s t ↔ MinimumCyclePair G u t s := by
  constructor <;> rintro ⟨hne,c,hc,hlen,hN⟩
  · exact ⟨hne.symm,c,hc,hlen,hN.trans (Set.pair_comm s t)⟩
  · exact ⟨hne.symm,c,hc,hlen,hN.trans (Set.pair_comm t s)⟩

theorem minimumCyclePair_adj {V : Type*} (G : SimpleGraph V) (u s t : V)
    (h : MinimumCyclePair G u s t) : G.Adj u s ∧ G.Adj u t := by
  obtain ⟨_,c,_,_,hN⟩ := h
  have hs : s ∈ c.toSubgraph.neighborSet u := by rw [hN]; simp
  have ht : t ∈ c.toSubgraph.neighborSet u := by rw [hN]; simp
  exact ⟨c.toSubgraph.adj_sub hs,c.toSubgraph.adj_sub ht⟩

/-- The middle of a two-edge link is forced into every allowed pair.
The three neighbours are explicit; no counting of cycles is used. -/
theorem two_pair_link_forces_middle
    {V : Type*} (P : V → V → Prop) (a b c : V)
    (hsym : ∀ x y, P x y → P y x)
    (hallowed : ∀ x y, P x y → (x=a ∨ x=b ∨ x=c) ∧
      (y=a ∨ y=b ∨ y=c) ∧ x ≠ y)
    (hbc : ¬ P b c) :
    ∀ x y, P x y → x=a ∨ y=a := by
  intro x y hxy
  obtain ⟨hx,hy,hne⟩ := hallowed x y hxy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  all_goals first | exact Or.inl rfl | exact Or.inr rfl |
    exact False.elim (hne rfl) | exact False.elim (hbc hxy) |
    exact False.elim (hbc (hsym _ _ hxy))

/-- A non-singleton proper subfamily of the three possible unordered
pairs consists of exactly two pairs and has one of three middles. -/
theorem proper_nonsingle_triangle_link
    (A B C : Prop)
    (htwo : (A ∧ B) ∨ (A ∧ C) ∨ (B ∧ C))
    (hproper : ¬ (A ∧ B ∧ C)) :
    (A ∧ B ∧ ¬ C) ∨ (A ∧ C ∧ ¬ B) ∨ (B ∧ C ∧ ¬ A) := by
  tauto

theorem minimumCyclePair_allowed_of_neighbour_triple
    {V : Type*} (G : SimpleGraph V) (u a b c : V)
    (hall : ∀ x, G.Adj u x → x=a ∨ x=b ∨ x=c) :
    ∀ x y, MinimumCyclePair G u x y →
      (x=a ∨ x=b ∨ x=c) ∧ (y=a ∨ y=b ∨ y=c) ∧ x ≠ y := by
  intro x y hxy
  have hh := minimumCyclePair_adj G u x y hxy
  exact ⟨hall x hh.1,hall y hh.2,hxy.1⟩

#print axioms minimumCyclePair_adj
#print axioms two_pair_link_forces_middle
end GillibertGeodesicDeletion
