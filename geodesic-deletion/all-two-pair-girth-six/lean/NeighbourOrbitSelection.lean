import Mathlib

namespace GillibertGeodesicDeletion
open SimpleGraph

def NeighbourInAutomorphismOrbit {V : Type*} (G : SimpleGraph V)
    (u s x y : V) : Prop :=
  ∃ φ : G ≃g G, φ x = u ∧ φ y = s

theorem neighbour_orbit_map_iff {V : Type*} (G : SimpleGraph V)
    (u s x y : V) (φ : G ≃g G) :
    NeighbourInAutomorphismOrbit G u s (φ x) (φ y) ↔
      NeighbourInAutomorphismOrbit G u s x y := by
  constructor
  · rintro ⟨ψ,hx,hy⟩
    exact ⟨φ.trans ψ,hx,hy⟩
  · rintro ⟨ψ,hx,hy⟩
    refine ⟨φ.symm.trans ψ,?_,?_⟩ <;> simpa using ‹_›

/-- A source-neighbour orbit in an invariant two-factor is either all
neighbours or a unique equivariant neighbour selection at every vertex.
The latter selection is a permutation; parity is not used in this lemma. -/
theorem neighbour_orbit_complete_or_equivariant_selection
    {V : Type*} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel F.Adj]
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (hF : ∀ x, F.degree x = 2)
    (hinv : ∀ (φ : G ≃g G) x y, F.Adj (φ x) (φ y) ↔ F.Adj x y)
    (u s : V) (hus : F.Adj u s) :
    (∀ x y, F.Adj x y → NeighbourInAutomorphismOrbit G u s x y) ∨
    ∃ succ : V → V, (∀ x, F.Adj x (succ x)) ∧
      (∀ x y, NeighbourInAutomorphismOrbit G u s x y ↔ y = succ x) ∧
      (∀ (φ : G ≃g G) x, succ (φ x) = φ (succ x)) ∧ Function.Bijective succ := by
  classical
  let O := NeighbourInAutomorphismOrbit G u s
  have hOF : ∀ x y, O x y → F.Adj x y := by
    rintro x y ⟨φ,hx,hy⟩
    apply (hinv φ x y).mp
    simpa only [hx,hy] using hus
  have hO (φ : G ≃g G) (x y : V) : O (φ x) (φ y) ↔ O x y :=
    neighbour_orbit_map_iff G u s x y φ
  have hos : O u s := ⟨1,rfl,rfl⟩
  by_cases hother : ∃ b, F.Adj u b ∧ b ≠ s ∧ O u b
  · obtain ⟨b,hub,hbs,hob⟩ := hother
    have heq : ({s,b} : Finset V) = F.neighborFinset u := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simpa using ‹_›
      · simp [hF,hbs.symm]
    have hbase : ∀ y, F.Adj u y → O u y := by
      intro y hy
      have hm : y ∈ ({s,b} : Finset V) := by rw [heq]; simpa using hy
      simp only [Finset.mem_insert,Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact hos
      · exact hob
    left
    intro x y hxy
    obtain ⟨φ,hφ⟩ := hVT x u
    have hFφ : F.Adj u (φ y) := by
      have hh := (hinv φ x y).mpr hxy
      simpa only [hφ] using hh
    have hh := hbase (φ y) hFφ
    apply (hO φ x y).mp
    simpa only [hφ] using hh
  · have hbase : ∀ y, O u y → y=s := by
      intro y hy
      by_contra hys
      exact hother ⟨y,hOF u y hy,hys,hy⟩
    have huniq : ∀ x, ∃! y, O x y := by
      intro x
      obtain ⟨φ,hφ⟩ := hVT u x
      have hex : O x (φ s) := by
        have hh := (hO φ u s).mpr hos
        simpa only [hφ] using hh
      refine ⟨φ s,hex,?_⟩
      intro y hy
      have hback : O u (φ.symm y) := by
        have hh := (hO φ.symm x y).mpr hy
        have hb : φ.symm x = u := by rw [← hφ]; simp
        simpa only [hb] using hh
      have he := hbase (φ.symm y) hback
      exact φ.symm.injective (by simpa using he)
    let succ : V → V := fun x => Classical.choose (huniq x)
    have hsucc (x : V) : O x (succ x) := (Classical.choose_spec (huniq x)).1
    have hiff (x y : V) : O x y ↔ y=succ x := by
      constructor
      · intro hy
        exact (Classical.choose_spec (huniq x)).2 y hy
      · rintro rfl
        exact hsucc x
    have hequiv (φ : G ≃g G) (x : V) : succ (φ x) = φ (succ x) := by
      exact ((hiff (φ x) (φ (succ x))).mp ((hO φ x (succ x)).mpr (hsucc x))).symm
    have hsurj : Function.Surjective succ := by
      intro y
      obtain ⟨φ,hφ⟩ := hVT (succ u) y
      exact ⟨φ u,(hequiv φ u).trans hφ⟩
    refine Or.inr ⟨succ,(fun x => hOF x (succ x) (hsucc x)),hiff,hequiv,?_⟩
    exact ⟨Finite.injective_iff_surjective.mpr hsurj,hsurj⟩

#print axioms neighbour_orbit_complete_or_equivariant_selection
end GillibertGeodesicDeletion
