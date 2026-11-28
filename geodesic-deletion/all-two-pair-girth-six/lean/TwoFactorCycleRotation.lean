import TwoRegularCycleSupply
import NeighbourOrbitSelection

namespace GillibertGeodesicDeletion
open SimpleGraph

private theorem two_factor_neighbour_eq
    {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (hdeg : ∀ x, F.degree x = 2) {x a b z : V}
    (ha : F.Adj x a) (hb : F.Adj x b) (hab : a ≠ b) (hz : F.Adj x z) : z = a ∨ z = b := by
  classical
  have hsub : ({a,b} : Finset V) ⊆ F.neighborFinset x := by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact (F.mem_neighborFinset x y).mpr ha
    · exact (F.mem_neighborFinset x y).mpr hb
  have he : ({a,b} : Finset V) = F.neighborFinset x :=
    Finset.eq_of_subset_of_card_le hsub (by simp [hdeg,hab])
  have hm : z ∈ ({a,b} : Finset V) := by rw [he]; exact (F.mem_neighborFinset x z).mpr hz
  simpa using hm

/-- Mapping an ordered two-edge segment of a two-factor cycle forward
forces an automorphism to rotate that entire cycle by one step. -/
theorem two_factor_cycle_rotation_step
    {V : Type*} [Fintype V] (G F : SimpleGraph V) [DecidableRel F.Adj]
    (hdeg : ∀ x, F.degree x = 2)
    (φ : G ≃g G) (hinv : ∀ x y, F.Adj (φ x) (φ y) ↔ F.Adj x y)
    {u : V} (c : F.Walk u u) (hc : c.IsCycle)
    (h0 : φ u = c.getVert 1) (h1 : φ (c.getVert 1) = c.getVert 2) :
    ∀ i, i < c.length → φ (c.getVert i) = c.getVert (i+1) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hil
    by_cases hi0 : i = 0
    · simpa only [hi0,Walk.getVert_zero,Nat.zero_add] using h0
    by_cases hi1 : i = 1
    · simpa only [hi1] using h1
    have hi2 : 2 ≤ i := by omega
    have hprev := c.adj_getVert_succ (by omega : i-1 < c.length)
    have hprev' : F.Adj (c.getVert i) (c.getVert (i-1)) := by
      simpa only [show i-1+1=i by omega] using hprev.symm
    have hnext := c.adj_getVert_succ hil
    have hne : c.getVert (i-1) ≠ c.getVert (i+1) := by
      intro he
      by_cases hend : i+1 = c.length
      · have he' : c.getVert (i-1) = c.getVert 0 := by simpa only [hend,Walk.getVert_length,Walk.getVert_zero] using he
        have hh := hc.getVert_injOn' (by omega : i-1 ≤ c.length-1)
          (by omega : 0 ≤ c.length-1) he'
        omega
      · have hh := hc.getVert_injOn' (by omega : i-1 ≤ c.length-1)
          (by omega : i+1 ≤ c.length-1) he
        omega
    have hm : F.Adj (c.getVert i) (φ (c.getVert i)) := by
      have hh := (hinv _ _).mpr hprev
      have hp := ih (i-1) (by omega) (by omega)
      simpa only [show i-1+1=i by omega,hp] using hh
    rcases two_factor_neighbour_eq F hdeg hprev' hnext hne hm with he | he
    · have hp := ih (i-2) (by omega) (by omega)
      have heq : φ (c.getVert i) = φ (c.getVert (i-2)) := by
        rw [hp,show i-2+1=i-1 by omega]
        exact he
      have hh := hc.getVert_injOn' (by omega : i ≤ c.length-1)
        (by omega : i-2 ≤ c.length-1) (φ.injective heq)
      omega
    · exact he

/-- Iteration of the actual global automorphism realizes every rotation
up to the closing vertex of the cycle. -/
theorem two_factor_cycle_rotation_pow
    {V : Type*} [Fintype V] (G F : SimpleGraph V) [DecidableRel F.Adj]
    (hdeg : ∀ x, F.degree x = 2)
    (φ : G ≃g G) (hinv : ∀ x y, F.Adj (φ x) (φ y) ↔ F.Adj x y)
    {u : V} (c : F.Walk u u) (hc : c.IsCycle)
    (h0 : φ u = c.getVert 1) (h1 : φ (c.getVert 1) = c.getVert 2) :
    ∀ k i, i+k ≤ c.length → (φ^k) (c.getVert i) = c.getVert (i+k) := by
  intro k
  induction k with
  | zero => intro i hi; simp
  | succ k ih =>
    intro i hi
    rw [pow_succ']
    change φ ((φ^k) (c.getVert i)) = c.getVert (i+(k+1))
    rw [ih i (by omega),two_factor_cycle_rotation_step G F hdeg φ hinv c hc h0 h1
      (i+k) (by omega)]
    congr 1

/-- A one-step global rotation supplies an actual global half-turn
of any even factor cycle, not just a square. -/
theorem even_factor_cycle_half_turn_of_ordered_step
    {V : Type*} [Fintype V] (G F : SimpleGraph V) [DecidableRel F.Adj]
    (hdeg : ∀ x, F.degree x = 2)
    (φ : G ≃g G) (hinv : ∀ x y, F.Adj (φ x) (φ y) ↔ F.Adj x y)
    {u : V} (c : F.Walk u u) (hc : c.IsCycle) (r : ℕ) (hlen : c.length = 2*r)
    (h0 : φ u = c.getVert 1) (h1 : φ (c.getVert 1) = c.getVert 2) :
    ∃ χ : G ≃g G, χ u = c.getVert r ∧ χ (c.getVert r) = u ∧
      ∀ i, i ≤ r → χ (c.getVert i) = c.getVert (i+r) := by
  have hpow := two_factor_cycle_rotation_pow G F hdeg φ hinv c hc h0 h1
  refine ⟨φ^r,?_,?_,?_⟩
  · simpa only [Walk.getVert_zero,Nat.zero_add] using hpow r 0 (by omega)
  · have hh := hpow r r (by omega)
    simpa only [← two_mul r,← hlen,Walk.getVert_length] using hh
  · intro i hi
    exact hpow r i (by omega)

/-- The complete factor-dart orbit supplies the ordered global step
needed for an even-cycle half-turn. -/
theorem even_factor_cycle_half_turn_of_complete_dart_orbit
    {V : Type*} [Fintype V] (G F : SimpleGraph V) [DecidableRel F.Adj]
    (hdeg : ∀ x, F.degree x = 2)
    (hinv : ∀ (φ : G ≃g G) x y, F.Adj (φ x) (φ y) ↔ F.Adj x y)
    {u : V} (c : F.Walk u u) (hc : c.IsCycle) (r : ℕ) (hlen : c.length = 2*r)
    (hcomplete : ∀ x y, F.Adj x y → NeighbourInAutomorphismOrbit G u (c.getVert 1) x y) :
    ∃ χ : G ≃g G, χ u = c.getVert r ∧ χ (c.getVert r) = u ∧
      ∀ i, i ≤ r → χ (c.getVert i) = c.getVert (i+r) := by
  have hthree := hc.three_le_length
  obtain ⟨ψ,hψ0,hψ1⟩ := hcomplete (c.getVert 1) (c.getVert 2)
    (c.adj_getVert_succ (by omega : 1 < c.length))
  apply even_factor_cycle_half_turn_of_ordered_step G F hdeg ψ.symm (hinv ψ.symm) c hc r hlen
  · simpa using congrArg ψ.symm hψ0.symm
  · simpa using congrArg ψ.symm hψ1.symm

#print axioms two_factor_cycle_rotation_step
#print axioms two_factor_cycle_rotation_pow
#print axioms even_factor_cycle_half_turn_of_ordered_step
#print axioms even_factor_cycle_half_turn_of_complete_dart_orbit
end GillibertGeodesicDeletion
