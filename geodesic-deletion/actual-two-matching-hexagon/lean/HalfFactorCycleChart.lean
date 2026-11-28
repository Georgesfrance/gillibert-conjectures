import TwoFactorPrefixAlignment
import EvenFactorNoBypassContact

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- The exact half-factor-prefix predicate supplies its component cycle
and every ordered prefix-coordinate equality; no chart is assumed. -/
theorem half_factor_prefix_has_even_cycle_chart
    {V : Type*} [Fintype V] (G F : SimpleGraph V) [DecidableRel F.Adj]
    (hdeg : ∀ x, F.degree x = 2) (r : ℕ)
    (hFlen : ∀ x (c : F.Walk x x), c.IsCycle → c.length = 2*r)
    {u v : V} (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hhalf : HasHalfFactorPrefix F p (2*r)) :
    ∃ c : F.Walk u u, c.IsCycle ∧ c.length = 2*r ∧
      ∀ i, i ≤ r → p.getVert i = c.getVert i := by
  obtain ⟨j,hj,hjlen,hjl,hprefix⟩ := hhalf
  have hje : j = r := by omega
  subst j
  let q : F.Walk u (p.getVert r) := (p.take r).transfer F hprefix
  have hqlen : q.length = r := by
    simp only [q,Walk.length_transfer,Walk.take_length,Nat.min_eq_left hjl]
  have hshort := SimpleGraph.length_eq_dist_of_subwalk hp (p.isSubwalk_take r)
  have hq : q.IsPath := ((p.take r).isPath_of_length_eq_dist hshort).transfer hprefix
  obtain ⟨c,hc,hci⟩ := factor_path_has_oriented_cycle_prefix F hdeg q hq (by omega)
  have hclen := hFlen u c hc
  refine ⟨c,hc,hclen,?_⟩
  intro i hi
  have he : q.getVert i = p.getVert i := by
    change ((p.take r).transfer F hprefix).getVert i = p.getVert i
    rw [factor_transfer_getVert,Walk.take_getVert,Nat.min_eq_right hi]
  exact he.symm.trans (hci i (by omega) (by omega))

#print axioms half_factor_prefix_has_even_cycle_chart
end GillibertGeodesicDeletion
