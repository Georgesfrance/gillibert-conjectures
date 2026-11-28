import EvenGirthRigidity
import EvenThetaRigidity

namespace GillibertGeodesicDeletion
open SimpleGraph

private theorem cycle_append_of_endpoint_intersection {V : Type*} {G : SimpleGraph V}
    {u z : V} (a : G.Walk u z) (b : G.Walk z u)
    (ha : a.IsPath) (hb : b.IsPath) (hl : 1 < a.length)
    (hi : ∀ w, w ∈ a.support → w ∈ b.support → w=u ∨ w=z) :
    (a.append b).IsCycle := by
  apply ha.isCycle_append hb _ (Or.inl hl)
  apply List.disjoint_left.mpr
  intro w hwa hwb
  have hau : u ∉ a.support.tail := by
    have hh := ha.support_nodup
    rw [← a.cons_tail_support,List.nodup_cons] at hh
    exact hh.1
  have hbz : z ∉ b.support.tail := by
    have hh := hb.support_nodup
    rw [← b.cons_tail_support,List.nodup_cons] at hh
    exact hh.1
  rcases hi w (List.mem_of_mem_tail hwa) (List.mem_of_mem_tail hwb) with h | h
  · exact hau (h ▸ hwa)
  · exact hbz (h ▸ hwb)

/-- A shortest prefix hitting the antipode from outside a minimum even
cycle supplies the third arm of an impossible rigid theta. -/
theorem rigid_even_cycle_excludes_external_antipodal_geodesic {V : Type*}
    {G : SimpleGraph V} {u v : V} (r : ℕ) (hr : 2 ≤ r)
    (hR : EvenCyclePairRigid G r)
    (c : G.Walk u u) (hc : c.IsCycle) (hlen : c.length = 2*r)
    (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hrp : r ≤ p.length) (hanti : c.getVert r = p.getVert r)
    (havoid : ∀ i, 0 < i → i < r → p.getVert i ∉ c.support) : False := by
  let a : G.Walk u (c.getVert r) := (p.take r).copy rfl hanti.symm
  let b := (c.take r).reverse
  let d := c.drop r
  have hale : a.length=r := by simp [a,Walk.take_length,Nat.min_eq_left hrp]
  have hb : b.length=r := by simp [b,Walk.take_length]; omega
  have hd : d.length=r := by simp [d,Walk.drop_length,hlen]; omega
  have ha : a.IsPath := by
    have hshort := SimpleGraph.length_eq_dist_of_subwalk hp (p.isSubwalk_take r)
    simpa [a] using (p.take r).isPath_of_length_eq_dist hshort
  have happ : ((c.take r).append (c.drop r)).IsCycle := by simpa using hc
  have hcn : ¬ (c.take r).Nil := by
    intro hn
    have hz := hn.length_eq_zero
    have hh : (c.take r).length = r := by
      rw [Walk.take_length]
      exact Nat.min_eq_left (by omega)
    omega
  have hdn : ¬ (c.drop r).Nil := by
    intro hn
    have hz := hn.length_eq_zero
    have hh : (c.drop r).length = r := hd
    omega
  have hbpath : b.IsPath := (happ.isPath_of_append_left hdn).reverse
  have hdpath : d.IsPath := happ.isPath_of_append_right hcn
  have hinter (w : V) (hwa : w ∈ a.support) (hwc : w ∈ c.support) : w=u ∨ w=c.getVert r := by
    obtain ⟨j,hj,hjle⟩ := Walk.mem_support_iff_exists_getVert.mp hwa
    have hjr : j ≤ r := by omega
    have hget : a.getVert j = p.getVert j := by simp [a,Walk.getVert_copy,Walk.take_getVert,Nat.min_eq_right hjr]
    have hwp : p.getVert j = w := hget.symm.trans hj
    by_cases hj0 : j=0
    · left; simpa [hj0] using hwp.symm
    by_cases hje : j=r
    · right; simpa [hje,← hanti] using hwp.symm
    exact False.elim (havoid j (by omega) (by omega) (hwp ▸ hwc))
  have hcb : (a.append b).IsCycle := by
    apply cycle_append_of_endpoint_intersection a b ha hbpath (by omega)
    intro w hwa hwb
    exact hinter w hwa ((c.isSubwalk_take r).support_subset (by simpa [b] using hwb))
  have hcd : (a.append d).IsCycle := by
    apply cycle_append_of_endpoint_intersection a d ha hdpath (by omega)
    intro w hwa hwd
    exact hinter w hwa ((c.isSubwalk_drop r).support_subset hwd)
  have hne : b.getVert 1 ≠ d.getVert 1 := by
    have hbase := hc.getVert_sub_one_ne_getVert_add_one (i:=r) (by omega)
    simpa [b,d,Walk.getVert_reverse,Walk.take_getVert,Walk.take_length,
      Walk.drop_getVert,Nat.min_eq_left (by omega : r ≤ c.length),
      Nat.min_eq_left (by omega : r-1 ≤ r)] using hbase
  exact theta_impossible_of_even_cycle_pair_rigid r hr hR a b d hale hb hd hcb hcd hne

#print axioms rigid_even_cycle_excludes_external_antipodal_geodesic
/-- Local failure of Geodesic Deletion contradicts global pair rigidity
for minimum even cycles. This implication has no cubicity assumption. -/
theorem no_even_geodesic_bypass_contradicts_pair_rigidity {V : Type*}
    {G : SimpleGraph V} {u v s t : V}
    (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hus : G.Adj u s) (hut : G.Adj u t)
    (hsout : s ∉ p.support) (htout : t ∉ p.support)
    (hno : ¬ (G.induce {z | z ∉ p.support}).Reachable
      ⟨s,hsout⟩ ⟨t,htout⟩)
    (q : G.Walk s t)
    (hc : ((q.cons hus).concat hut.symm).IsCycle)
    (r : ℕ) (hlen : ((q.cons hus).concat hut.symm).length = 2*r)
    (hmin : ((q.cons hus).concat hut.symm).length = G.girth)
    (hR : EvenCyclePairRigid G r) : False := by
  have hr : 2 ≤ r := by have := hc.three_le_length; omega
  obtain ⟨hrp,hanti,havoid⟩ := minimum_even_cycle_antipode_of_no_bypass
    p hp hus hut hsout htout hno q hc r hlen hmin
  exact rigid_even_cycle_excludes_external_antipodal_geodesic
    r hr hR ((q.cons hus).concat hut.symm) hc hlen p hp hrp hanti havoid

#print axioms no_even_geodesic_bypass_contradicts_pair_rigidity
end GillibertGeodesicDeletion
