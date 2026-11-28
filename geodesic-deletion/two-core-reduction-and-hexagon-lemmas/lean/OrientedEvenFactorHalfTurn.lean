import TwoFactorCycleRotation
import EquivariantOddOrientation

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- A coherent equivariant orientation supplies a global half-turn
of every even factor cycle, with no odd-cycle hypothesis. -/
theorem even_factor_cycle_half_turn_of_equivariant_orientation
    {V : Type*} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel F.Adj]
    (hdeg : ∀ x, F.degree x = 2)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (hinv : ∀ (φ : G ≃g G) x y, F.Adj (φ x) (φ y) ↔ F.Adj x y)
    (f : V → V) (hf : ∀ x, F.Adj x (f x))
    (heq : ∀ (φ : G ≃g G) x, f (φ x) = φ (f x))
    (hbij : Function.Bijective f) (hnonmut : ∀ x, f (f x) ≠ x)
    {u : V} (c : F.Walk u u) (hc : c.IsCycle) (r : ℕ) (hlen : c.length = 2*r)
    (hfirst : c.getVert 1 = f u) :
    ∃ χ : G ≃g G, χ u = c.getVert r ∧ χ (c.getVert r) = u ∧
      ∀ i, i ≤ r → χ (c.getVert i) = c.getVert (i+r) := by
  have hthree := hc.three_le_length
  have h20 : c.getVert 2 ≠ u := by
    intro he
    have he' : c.getVert 2 = c.getVert 0 := by simpa only [Walk.getVert_zero] using he
    have hh := hc.getVert_injOn' (by omega : 2 ≤ c.length-1)
      (by omega : 0 ≤ c.length-1) he'
    omega
  have hedge := degree_two_nonmutual_selection_orients_edges F hdeg f hf hbij hnonmut
  have hnext : c.getVert 2 = f (c.getVert 1) := by
    rcases (hedge _ _).mp (c.adj_getVert_succ (by omega : 1 < c.length)) with he | he
    · exact he
    · exact False.elim (h20 (hbij.1 (he.symm.trans hfirst)))
  obtain ⟨φ,hφ⟩ := hVT u (c.getVert 1)
  have hφ1 : φ (c.getVert 1) = c.getVert 2 := by
    calc
      φ (c.getVert 1) = φ (f u) := congrArg φ hfirst
      _ = f (φ u) := (heq φ u).symm
      _ = f (c.getVert 1) := congrArg f hφ
      _ = c.getVert 2 := hnext.symm
  exact even_factor_cycle_half_turn_of_ordered_step G F hdeg φ (hinv φ) c hc r hlen hφ hφ1

#print axioms even_factor_cycle_half_turn_of_equivariant_orientation
end GillibertGeodesicDeletion
