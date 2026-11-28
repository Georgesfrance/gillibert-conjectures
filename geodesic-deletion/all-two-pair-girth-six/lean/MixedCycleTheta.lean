import MixedCycleContact
import EvenThetaRigidityOn

namespace GillibertGeodesicDeletion
open SimpleGraph

private theorem cycle_reverse_arms_internal_ne {V : Type*} {G : SimpleGraph V}
    {u z : V} (r i : ℕ) (hi : 0 < i) (hir : i < r)
    (b c : G.Walk u z) (hb : b.length=r) (hc : c.length=r)
    (hcycle : (b.append c.reverse).IsCycle) :
    b.reverse.getVert i ≠ c.reverse.getVert i := by
  intro he
  have hget : (b.append c.reverse).getVert (r-i) =
      (b.append c.reverse).getVert (r+i) := by
    rw [Walk.getVert_append,if_pos (by omega),
      Walk.getVert_append,if_neg (by omega)]
    simpa [Walk.getVert_reverse,hb,hc] using he
  have hinj := hcycle.getVert_injOn
    (by change 1 ≤ r-i ∧ r-i ≤ (b.append c.reverse).length; simp only [Walk.length_append,Walk.length_reverse,hb,hc]; omega)
    (by change 1 ≤ r+i ∧ r+i ≤ (b.append c.reverse).length; simp only [Walk.length_append,Walk.length_reverse,hb,hc]; omega)
    hget
  omega

/-- Orbit-restricted rigidity suffices once any one theta arm has an
internal vertex whose pair belongs to that orbit. -/
theorem theta_impossible_of_predicate_witness {V : Type*} {G : SimpleGraph V}
    {u z : V} (r : ℕ) (P : V → V → V → Prop)
    (hR : EvenCyclePairRigidOn G r P)
    (a b c : G.Walk u z) (ha : a.length=r) (hb : b.length=r) (hc : c.length=r)
    (hab : (a.append b.reverse).IsCycle)
    (hac : (a.append c.reverse).IsCycle)
    (hbc : (b.append c.reverse).IsCycle)
    (hw : ∃ i, 0 < i ∧ i < r ∧
      (P (a.getVert i) (a.getVert (i+1)) (a.getVert (i-1)) ∨
       P (b.getVert i) (b.getVert (i+1)) (b.getVert (i-1)) ∨
       P (c.getVert i) (c.getVert (i+1)) (c.getVert (i-1)))) : False := by
  obtain ⟨i,hi,hir,hP⟩ := hw
  rcases hP with hP | hP | hP
  · exact theta_impossible_of_even_cycle_pair_rigid_on r i hi hir P hR
      a b.reverse c.reverse ha (by simpa using hb) (by simpa using hc)
      hab hac hP (cycle_reverse_arms_internal_ne r i hi hir b c hb hc hbc)
  · have hba : (b.append a.reverse).IsCycle := by
      simpa [Walk.reverse_append] using hab.reverse
    exact theta_impossible_of_even_cycle_pair_rigid_on r i hi hir P hR
      b a.reverse c.reverse hb (by simpa using ha) (by simpa using hc)
      hba hbc hP (cycle_reverse_arms_internal_ne r i hi hir a c ha hc hac)
  · have hca : (c.append a.reverse).IsCycle := by
      simpa [Walk.reverse_append] using hac.reverse
    have hcb : (c.append b.reverse).IsCycle := by
      simpa [Walk.reverse_append] using hbc.reverse
    exact theta_impossible_of_even_cycle_pair_rigid_on r i hi hir P hR
      c a.reverse b.reverse hc (by simpa using ha) (by simpa using hb)
      hca hcb hP (cycle_reverse_arms_internal_ne r i hi hir a b ha hb hab)

#print axioms theta_impossible_of_predicate_witness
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


theorem antipodal_prefix_supplies_three_equal_arms {V : Type*}
    {G : SimpleGraph V} {u v : V} (r : ℕ) (hr : 2 ≤ r)
    (c : G.Walk u u) (hc : c.IsCycle) (hlen : c.length = 2*r)
    (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hrp : r ≤ p.length) (hanti : c.getVert r = p.getVert r)
    (havoid : ∀ i, 0 < i → i < r → p.getVert i ∉ c.support) :
    ∃ a b d : G.Walk u (c.getVert r),
      a.length=r ∧ b.length=r ∧ d.length=r ∧
      (a.append b.reverse).IsCycle ∧ (a.append d.reverse).IsCycle ∧
      (b.append d.reverse).IsCycle := by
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

  refine ⟨a,b.reverse,d.reverse,hale,by simpa using hb,by simpa using hd,?_,?_,?_⟩
  · simpa using hcb
  · simpa using hcd
  · simpa [b,d] using hc

#print axioms antipodal_prefix_supplies_three_equal_arms
/-- The mixed-cycle local contradiction, separating the metric proof from
its orbit/orientation witness. Every geometric hypothesis is explicit. -/
theorem mixed_no_bypass_contradicts_orbit_rigidity
    {V : Type*} (G F M : SimpleGraph V) (hdecomp : G = F ⊔ M)
    (h : ℕ)
    (hminimum : ∀ (u : V) (c : G.Walk u u), c.IsCycle →
      WalkUsesMatching M c → h ≤ c.length)
    (hFodd : ∀ (u : V) (c : F.Walk u u), c.IsCycle → Odd c.length)
    (r : ℕ) (heven : h=2*r) (P : V → V → V → Prop)
    (hR : EvenCyclePairRigidOn G r P)
    (hwitness : ∀ {a z : V} (p q t : G.Walk a z),
      p.length=r → q.length=r → t.length=r →
      (p.append q.reverse).IsCycle → (p.append t.reverse).IsCycle →
      (q.append t.reverse).IsCycle →
      ∃ i, 0 < i ∧ i < r ∧
        (P (p.getVert i) (p.getVert (i+1)) (p.getVert (i-1)) ∨
         P (q.getVert i) (q.getVert (i+1)) (q.getVert (i-1)) ∨
         P (t.getVert i) (t.getVert (i+1)) (t.getVert (i-1))))
    {u v s t : V} (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hus : G.Adj u s) (hut : G.Adj u t) (hMs : M.Adj u s)
    (hsout : s ∉ p.support) (htout : t ∉ p.support)
    (hno : ¬ (G.induce {z | z ∉ p.support}).Reachable ⟨s,hsout⟩ ⟨t,htout⟩)
    (q : G.Walk s t) (hc : ((q.cons hus).concat hut.symm).IsCycle)
    (hlen : ((q.cons hus).concat hut.symm).length = h) : False := by
  obtain ⟨r',hr',hhe,hrp,hanti,havoid⟩ := minimum_mixed_cycle_antipode_of_no_bypass
    G F M hdecomp h hminimum hFodd p hp hus hut hMs hsout htout hno q hc hlen
  have hre : r'=r := by omega
  subst r'
  obtain ⟨a,b,d,ha,hb,hd,hab,had,hbd⟩ := antipodal_prefix_supplies_three_equal_arms
    r hr' ((q.cons hus).concat hut.symm) hc (hlen.trans heven) p hp hrp hanti havoid
  exact theta_impossible_of_predicate_witness r P hR a b d ha hb hd hab had hbd
    (hwitness a b d ha hb hd hab had hbd)

#print axioms mixed_no_bypass_contradicts_orbit_rigidity
end GillibertGeodesicDeletion
