import OddCycleSelection

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- A mutual equivariant neighbour choice propagates by vertex transitivity
to an involution everywhere, forbidden on any odd cycle of a2factor. -/
theorem equivariant_neighbour_selection_no_mutual
    {V : Type*} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel F.Adj]
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (hdeg : ∀ x, F.degree x=2)
    (succ : V → V) (hsucc : ∀ x, F.Adj x (succ x))
    (hequiv : ∀ (φ : G ≃g G) x, succ (φ x) = φ (succ x))
    {u : V} (c : F.Walk u u) (hc : c.IsCycle) (hodd : Odd c.length) :
    ∀ x, succ (succ x) ≠ x := by
  intro x hmutual
  have hinv : Function.Involutive succ := by
    intro y
    obtain ⟨φ,hφ⟩ := hVT x y
    calc
      succ (succ y) = succ (succ (φ x)) := by rw [hφ]
      _ = succ (φ (succ x)) := by rw [hequiv φ x]
      _ = φ (succ (succ x)) := hequiv φ (succ x)
      _ = φ x := congrArg φ hmutual
      _ = y := hφ
  exact no_involutive_neighbour_selection_on_odd_cycle F hdeg succ hsucc hinv c hc hodd

/-- A bijective nonmutual neighbour selection on a2factor orients every
edge coherently: its two neighbours are its successor and predecessor. -/
theorem degree_two_nonmutual_selection_orients_edges
    {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj]
    (hdeg : ∀ x, F.degree x=2)
    (succ : V → V) (hsucc : ∀ x, F.Adj x (succ x))
    (hbij : Function.Bijective succ) (hmutual : ∀ x, succ (succ x) ≠ x) :
    ∀ x y, F.Adj x y ↔ y=succ x ∨ x=succ y := by
  classical
  intro x y
  constructor
  · intro hxy
    obtain ⟨z,hzx⟩ := hbij.2 x
    have hpred : F.Adj x z := by simpa only [hzx] using (hsucc z).symm
    have hneq : succ x ≠ z := by
      intro he
      exact hmutual x ((congrArg succ he).trans hzx)
    have hsub : ({succ x,z} : Finset V) ⊆ F.neighborFinset x := by
      intro a ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with ha | ha
      · rw [ha]; exact (F.mem_neighborFinset x (succ x)).mpr (hsucc x)
      · rw [ha]; exact (F.mem_neighborFinset x z).mpr hpred
    have heq : ({succ x,z} : Finset V) = F.neighborFinset x :=
      Finset.eq_of_subset_of_card_le hsub (by simp [hdeg,hneq])
    have hym : y ∈ ({succ x,z} : Finset V) := by rw [heq]; exact (F.mem_neighborFinset x y).mpr hxy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hym
    rcases hym with hy | hy
    · exact Or.inl hy
    · exact Or.inr (by simpa only [hy] using hzx.symm)
  · rintro (hy | hy)
    · simpa only [hy] using hsucc x
    · simpa only [hy] using (hsucc y).symm

/-- Combined odd2factor orientation conclusion for an equivariant
bijective neighbour selection under ambient vertex transitivity. -/
theorem equivariant_odd_neighbour_selection_orients_edges
    {V : Type*} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel F.Adj]
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (hdeg : ∀ x, F.degree x=2)
    (succ : V → V) (hsucc : ∀ x, F.Adj x (succ x))
    (hequiv : ∀ (φ : G ≃g G) x, succ (φ x) = φ (succ x))
    (hbij : Function.Bijective succ)
    {u : V} (c : F.Walk u u) (hc : c.IsCycle) (hodd : Odd c.length) :
    (∀ x, succ (succ x) ≠ x) ∧
      ∀ x y, F.Adj x y ↔ y=succ x ∨ x=succ y := by
  have hmutual := equivariant_neighbour_selection_no_mutual G F hVT hdeg succ hsucc hequiv c hc hodd
  exact ⟨hmutual,degree_two_nonmutual_selection_orients_edges F hdeg succ hsucc hbij hmutual⟩

#print axioms equivariant_neighbour_selection_no_mutual
#print axioms degree_two_nonmutual_selection_orients_edges
#print axioms equivariant_odd_neighbour_selection_orients_edges
end GillibertGeodesicDeletion
