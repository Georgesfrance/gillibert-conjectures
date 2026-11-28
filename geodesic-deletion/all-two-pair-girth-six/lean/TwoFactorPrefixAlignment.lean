import FactorTwoStepCycle

namespace GillibertGeodesicDeletion
open SimpleGraph

set_option backward.isDefEq.respectTransparency.types false in
theorem factor_transfer_getVert
    {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (F : SimpleGraph V) (hF : ∀ e ∈ p.edges, e ∈ F.edgeSet) (i : ℕ) :
    (p.transfer F hF).getVert i = p.getVert i := by
  induction p generalizing i with
  | nil => simp [Walk.transfer]
  | cons h p ih =>
    cases i with
    | zero => simp [Walk.transfer]
    | succ i =>
      change (p.transfer F _).getVert i = p.getVert i
      exact ih _ i

private theorem factor_prefix_neighbour_eq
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

/-- A simple factor path and a factor cycle sharing their first edge
agree at every path index strictly before the cycle closes. -/
theorem two_factor_path_cycle_prefix_eq
    {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (hdeg : ∀ x, F.degree x = 2) {u v : V}
    (p : F.Walk u v) (hp : p.IsPath) (c : F.Walk u u) (hc : c.IsCycle)
    (hfirst : p.getVert 1 = c.getVert 1) :
    ∀ i, i ≤ p.length → i < c.length → p.getVert i = c.getVert i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hip hic
    by_cases hi0 : i = 0
    · simp [hi0]
    by_cases hi1 : i = 1
    · simpa only [hi1] using hfirst
    have hi2 : 2 ≤ i := by omega
    have hprev := c.adj_getVert_succ (by omega : i-2 < c.length)
    have hprev' : F.Adj (c.getVert (i-1)) (c.getVert (i-2)) := by
      simpa only [show i-2+1=i-1 by omega] using hprev.symm
    have hnext : F.Adj (c.getVert (i-1)) (c.getVert i) := by
      simpa only [show i-1+1=i by omega] using c.adj_getVert_succ (by omega : i-1 < c.length)
    have hne : c.getVert (i-2) ≠ c.getVert i := by
      intro he
      have hh := hc.getVert_injOn' (by omega : i-2 ≤ c.length-1)
        (by omega : i ≤ c.length-1) he
      omega
    have hpi : F.Adj (c.getVert (i-1)) (p.getVert i) := by
      have hh := p.adj_getVert_succ (by omega : i-1 < p.length)
      rw [ih (i-1) (by omega) (by omega) (by omega)] at hh
      simpa only [show i-1+1=i by omega] using hh
    rcases factor_prefix_neighbour_eq F hdeg hprev' hnext hne hpi with he | he
    · have hp2 := ih (i-2) (by omega) (by omega) (by omega)
      have heq : p.getVert i = p.getVert (i-2) := he.trans hp2.symm
      have hh := hp.getVert_injOn (by omega : i ≤ p.length)
        (by omega : i-2 ≤ p.length) heq
      omega
    · exact he

/-- A simple factor path of length at least two determines an oriented
component cycle agreeing with its entire pre-closing prefix. -/
theorem factor_path_has_oriented_cycle_prefix
    {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (hdeg : ∀ x, F.degree x = 2) {u v : V}
    (p : F.Walk u v) (hp : p.IsPath) (hl : 2 ≤ p.length) :
    ∃ c : F.Walk u u, c.IsCycle ∧
      ∀ i, i ≤ p.length → i < c.length → p.getVert i = c.getVert i := by
  have h01 : F.Adj u (p.getVert 1) := by
    simpa only [Walk.getVert_zero] using p.adj_getVert_succ (by omega : 0 < p.length)
  have h12 := p.adj_getVert_succ (by omega : 1 < p.length)
  have h02 : u ≠ p.getVert 2 := by
    intro he
    have he' : p.getVert 0 = p.getVert 2 := by simpa only [Walk.getVert_zero] using he
    have hh := hp.getVert_injOn (by omega : 0 ≤ p.length) hl he'
    omega
  obtain ⟨c,hc,hc1,_⟩ := factor_two_step_extends_cycle F hdeg h01 h12 h02
  exact ⟨c,hc,two_factor_path_cycle_prefix_eq F hdeg p hp c hc hc1.symm⟩

#print axioms factor_transfer_getVert
#print axioms two_factor_path_cycle_prefix_eq
#print axioms factor_path_has_oriented_cycle_prefix
end GillibertGeodesicDeletion
