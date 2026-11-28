import MixedCycleContact

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Without an M edge, an ambient walk transfers entirely to F. -/
theorem walk_edges_in_factor_of_not_uses_matching
    {V : Type*} (G F M : SimpleGraph V) (hdecomp : G=F⊔M)
    {u v : V} (p : G.Walk u v) (hnot : ¬ WalkUsesMatching M p) :
    ∀ e ∈ p.edges, e ∈ F.edgeSet := by
  intro e he
  have hg := p.edges_subset_edgeSet he
  rw [hdecomp,SimpleGraph.edgeSet_sup] at hg
  exact hg.elim id (fun hm => False.elim (hnot ⟨e,he,hm⟩))

theorem shorter_than_mixed_minimum_has_factor_cycle_length
    {V : Type*} (G F M : SimpleGraph V) (hdecomp : G=F⊔M)
    (g : ℕ) (hFmin : ∀ (u : V) (c : F.Walk u u), c.IsCycle → c.length=g)
    (h : ℕ) (hminimum : ∀ (u : V) (c : G.Walk u u), c.IsCycle →
      WalkUsesMatching M c → h ≤ c.length)
    {u : V} (c : G.Walk u u) (hc : c.IsCycle) (hlt : c.length<h) :
    c.length=g ∧ ∀ e ∈ c.edges, e ∈ F.edgeSet := by
  have hnot : ¬ WalkUsesMatching M c := by intro hm; have := hminimum u c hc hm; omega
  have hF := walk_edges_in_factor_of_not_uses_matching G F M hdecomp c hnot
  let d := c.transfer F hF
  have hd : d.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨?_,?_,?_⟩
    · simpa [d,Walk.isTrail_def] using hc.isTrail
    · intro he
      have hz := congrArg Walk.length he
      have hthree := hc.three_le_length
      simp only [d,Walk.length_transfer,Walk.length_nil] at hz
      omega
    · simpa [d] using (Walk.isCycle_def c).mp hc |>.2.2
  exact ⟨by simpa [d] using hFmin u d hd,hF⟩

/-- The exact replacement for odd-factor equal-arm rigidity: either the
three arms are equal, or the two short arms form an entire factor cycle.
This second alternative is a genuine obstruction for even factors. -/
theorem mixed_cycle_contact_metric_dichotomy
    {V : Type*} (G F M : SimpleGraph V) (hdecomp : G=F⊔M)
    (g : ℕ) (hFmin : ∀ (u : V) (c : F.Walk u u), c.IsCycle → c.length=g)
    (h : ℕ) (hminimum : ∀ (u : V) (c : G.Walk u u), c.IsCycle →
      WalkUsesMatching M c → h ≤ c.length)
    {u z : V} (p a b : G.Walk u z) (hp : p.length=G.dist u z)
    (hbase : (a.append b.reverse).length=h)
    (hca : (p.append a.reverse).IsCycle) (hMa : WalkUsesMatching M (p.append a.reverse))
    (hcb : (p.append b.reverse).IsCycle) :
    (p.length=a.length ∧ p.length=b.length ∧ h=2*p.length) ∨
    (g=2*p.length ∧ 2*p.length<h ∧ p.length=b.length ∧
      ∀ e ∈ p.edges, e ∈ F.edgeSet) := by
  have hpa := hp.le.trans (G.dist_le a)
  have hpb := hp.le.trans (G.dist_le b)
  have hmixed := hminimum u (p.append a.reverse) hca hMa
  simp only [Walk.length_append,Walk.length_reverse] at hbase hmixed
  have hbe : p.length=b.length := by omega
  by_cases hlt : 2*p.length<h
  · have hshort : (p.append b.reverse).length<h := by
      simp only [Walk.length_append,Walk.length_reverse]
      omega
    obtain ⟨hclen,hFedges⟩ := shorter_than_mixed_minimum_has_factor_cycle_length
      G F M hdecomp g hFmin h hminimum (p.append b.reverse) hcb hshort
    right
    refine ⟨?_,hlt,hbe,?_⟩
    · simp only [Walk.length_append,Walk.length_reverse] at hclen
      omega
    · intro e he
      exact hFedges e (by rw [Walk.edges_append]; exact List.mem_append.mpr (Or.inl he))
  · left
    exact ⟨by omega,hbe,by omega⟩

private theorem mixed_cycle_append_of_endpoint_intersection
    {V : Type*} {G : SimpleGraph V} {u z : V}
    (a : G.Walk u z) (b : G.Walk z u)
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

private theorem first_edge_mem_walk_edges {V : Type*} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) (hpos : 0 < p.length) :
    s(u,p.getVert 1) ∈ p.edges := by
  cases p with
  | nil => simp at hpos
  | cons h p => simp

/-- A first contact with a minimum mixed cycle is exactly its antipode.
The numerical cycle length h need not be the ordinary girth. -/
theorem first_contact_minimum_mixed_cycle_even_factor_dichotomy
    {V : Type*} (G F M : SimpleGraph V) (hdecomp : G = F ⊔ M)
    (h : ℕ)
    (hminimum : ∀ (u : V) (c : G.Walk u u), c.IsCycle →
      WalkUsesMatching M c → h ≤ c.length)
    (g : ℕ) (hFmin : ∀ (u : V) (c : F.Walk u u), c.IsCycle → c.length=g)
    {u v : V} (c : G.Walk u u) (hc : c.IsCycle) (hlen : c.length = h)
    (hfirstM : M.Adj u (c.getVert 1))
    (p : G.Walk u v) (hp : p.length = G.dist u v)
    (i : ℕ) (hi : 2 ≤ i) (hile : i ≤ p.length)
    (hbefore : ∀ j, 0 < j → j < i → p.getVert j ∉ c.support)
    (n : ℕ) (hnpos : 0 < n) (hnlt : n < c.length)
    (hpoint : p.getVert i = c.getVert n) :
    (i=n ∧ h=2*i) ∨
      (g=2*i ∧ 2*i<h ∧ i+n=h ∧ ∀ e ∈ (p.take i).edges, e ∈ F.edgeSet) := by
  let q : G.Walk u (c.getVert n) := (p.take i).copy rfl hpoint
  let a := c.take n
  let b := (c.drop n).reverse
  have hnle : n ≤ c.length := by omega
  have hql : q.length = i := by simp [q,Walk.take_length,Nat.min_eq_left hile]
  have hal : a.length = n := by simp [a,Walk.take_length,Nat.min_eq_left hnle]
  have hbl : b.length = c.length-n := by simp [b,Walk.drop_length]
  have hshort := SimpleGraph.length_eq_dist_of_subwalk hp (p.isSubwalk_take i)
  have hqdist : q.length = G.dist u (c.getVert n) := by simpa [q,hpoint] using hshort
  have hqpath : q.IsPath := q.isPath_of_length_eq_dist hqdist
  have happ : ((c.take n).append (c.drop n)).IsCycle := by simpa using hc
  have han : ¬ (c.take n).Nil := by
    intro hz; have := hz.length_eq_zero; have hh : (c.take n).length=n := hal; omega
  have hbn : ¬ (c.drop n).Nil := by
    rw [← Walk.length_eq_zero_iff,Walk.drop_length]
    omega
  have hapath : a.IsPath := happ.isPath_of_append_left hbn
  have hbpath : b.IsPath := (happ.isPath_of_append_right han).reverse
  have hinter (w : V) (hwq : w ∈ q.support) (hwc : w ∈ c.support) :
      w=u ∨ w=c.getVert n := by
    obtain ⟨j,hj,hjle⟩ := Walk.mem_support_iff_exists_getVert.mp hwq
    have hji : j ≤ i := by omega
    have hget : q.getVert j = p.getVert j := by
      simp [q,Walk.getVert_copy,Walk.take_getVert,Nat.min_eq_right hji]
    have hwp : p.getVert j = w := hget.symm.trans hj
    by_cases hj0 : j=0
    · left; simpa [hj0] using hwp.symm
    by_cases hje : j=i
    · right; exact hwp.symm.trans (hje ▸ hpoint)
    exact False.elim (hbefore j (by omega) (by omega) (hwp ▸ hwc))
  have hca : (q.append a.reverse).IsCycle := by
    apply mixed_cycle_append_of_endpoint_intersection q a.reverse hqpath hapath.reverse (by omega)
    intro w hwq hwa
    exact hinter w hwq ((c.isSubwalk_take n).support_subset (by simpa [a] using hwa))
  have hcb : (q.append b.reverse).IsCycle := by
    apply mixed_cycle_append_of_endpoint_intersection q b.reverse hqpath hbpath.reverse (by omega)
    intro w hwq hwb
    exact hinter w hwq ((c.isSubwalk_drop n).support_subset (by simpa [b] using hwb))
  have hbase : (a.append b.reverse).length = h := by
    simp only [Walk.length_append,Walk.length_reverse,hal,hbl]
    omega
  have hMedge : s(u,a.getVert 1) ∈ M.edgeSet := by
    change M.Adj u (a.getVert 1)
    simpa [a,Walk.take_getVert,Nat.min_eq_right hnpos] using hfirstM
  have hmixed : WalkUsesMatching M (q.append a.reverse) := by
    refine ⟨s(u,a.getVert 1),?_,hMedge⟩
    simp only [Walk.edges_append,List.mem_append,Walk.edges_reverse,List.mem_reverse]
    exact Or.inr (first_edge_mem_walk_edges a (by omega))
  have hD := mixed_cycle_contact_metric_dichotomy G F M hdecomp g hFmin h hminimum
    q a b hqdist hbase hca hmixed hcb
  rcases hD with ⟨hqa,hqb,hhe⟩ | ⟨hG,hless,hqb,hqF⟩
  · left
    exact ⟨by omega,by omega⟩
  · right
    refine ⟨by omega,by omega,by omega,?_⟩
    simpa [q] using hqF
#print axioms mixed_cycle_contact_metric_dichotomy
#print axioms first_contact_minimum_mixed_cycle_even_factor_dichotomy
end GillibertGeodesicDeletion