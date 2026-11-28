import EvenGirthRigidity

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- The metric and parity core of the mixed-cycle argument. The two
shortest contact arms coincide in length when every shorter cycle is odd. -/
theorem equal_arms_of_mixed_cycle_contact {V : Type*} {G : SimpleGraph V}
    {u z : V} (h : ℕ) (p a b : G.Walk u z)
    (hp : p.length = G.dist u z)
    (hbase : (a.append b.reverse).length = h)
    (hmixed : h ≤ (p.append a.reverse).length)
    (hc : (p.append b.reverse).IsCycle)
    (hodd : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length < h → Odd c.length) :
    p.length = a.length ∧ p.length = b.length ∧ h = 2*p.length := by
  have hpa : p.length ≤ a.length := hp.le.trans (G.dist_le a)
  have hpb : p.length ≤ b.length := hp.le.trans (G.dist_le b)
  simp only [Walk.length_append,Walk.length_reverse] at hbase hmixed
  have hbe : p.length = b.length := by omega
  have htw : 2*p.length = (p.append b.reverse).length := by
    simp only [Walk.length_append,Walk.length_reverse]
    omega
  have hnlt : ¬ (p.append b.reverse).length < h := by
    intro hlt
    obtain ⟨k,hk⟩ := hodd u (p.append b.reverse) hc hlt
    omega
  have hhe : h = 2*p.length := by omega
  exact ⟨by omega,hbe,hhe⟩

#print axioms equal_arms_of_mixed_cycle_contact
/-- A walk is mixed when at least one of its edges belongs to the selected
matching subgraph. Edge-set form makes transfer to the2factor transparent. -/
def WalkUsesMatching {V : Type*} {G : SimpleGraph V} (M : SimpleGraph V)
    {u v : V} (p : G.Walk u v) : Prop :=
  ∃ e, e ∈ p.edges ∧ e ∈ M.edgeSet

theorem odd_length_of_cycle_shorter_than_mixed_minimum
    {V : Type*} (G F M : SimpleGraph V) (hdecomp : G = F ⊔ M)
    (h : ℕ)
    (hminimum : ∀ (u : V) (c : G.Walk u u), c.IsCycle →
      WalkUsesMatching M c → h ≤ c.length)
    (hFodd : ∀ (u : V) (c : F.Walk u u), c.IsCycle → Odd c.length)
    (u : V) (c : G.Walk u u) (hc : c.IsCycle) (hlt : c.length < h) :
    Odd c.length := by
  have hnot : ¬ WalkUsesMatching M c := by
    intro hm
    have := hminimum u c hc hm
    omega
  have hFedges : ∀ e, e ∈ c.edges → e ∈ F.edgeSet := by
    intro e he
    have hge := c.edges_subset_edgeSet he
    rw [hdecomp,SimpleGraph.edgeSet_sup] at hge
    rcases hge with hF | hM
    · exact hF
    · exact False.elim (hnot ⟨e,he,hM⟩)
  let d := c.transfer F hFedges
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
  have ho := hFodd u d hd
  simpa [d] using ho

#print axioms odd_length_of_cycle_shorter_than_mixed_minimum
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
theorem first_contact_minimum_mixed_cycle_is_antipodal
    {V : Type*} (G F M : SimpleGraph V) (hdecomp : G = F ⊔ M)
    (h : ℕ)
    (hminimum : ∀ (u : V) (c : G.Walk u u), c.IsCycle →
      WalkUsesMatching M c → h ≤ c.length)
    (hFodd : ∀ (u : V) (c : F.Walk u u), c.IsCycle → Odd c.length)
    {u v : V} (c : G.Walk u u) (hc : c.IsCycle) (hlen : c.length = h)
    (hfirstM : M.Adj u (c.getVert 1))
    (p : G.Walk u v) (hp : p.length = G.dist u v)
    (i : ℕ) (hi : 2 ≤ i) (hile : i ≤ p.length)
    (hbefore : ∀ j, 0 < j → j < i → p.getVert j ∉ c.support)
    (n : ℕ) (hnpos : 0 < n) (hnlt : n < c.length)
    (hpoint : p.getVert i = c.getVert n) :
    i = n ∧ h = 2*i := by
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
  have hmixlen := hminimum u (q.append a.reverse) hca hmixed
  obtain ⟨hqa,hqb,hhe⟩ := equal_arms_of_mixed_cycle_contact h q a b hqdist
    hbase hmixlen hcb (odd_length_of_cycle_shorter_than_mixed_minimum G F M hdecomp h hminimum hFodd)
  exact ⟨by omega,by omega⟩

#print axioms first_contact_minimum_mixed_cycle_is_antipodal
/-- A minimum mixed cycle has no extra neighbour of its root on its
support. Only the mixed minimum is used, not ordinary girth. -/
theorem neighbour_on_minimum_mixed_cycle {V : Type*}
    {G : SimpleGraph V} (M : SimpleGraph V) (h : ℕ)
    (hminimum : ∀ (u : V) (c : G.Walk u u), c.IsCycle →
      WalkUsesMatching M c → h ≤ c.length)
    {u w : V} (c : G.Walk u u) (hc : c.IsCycle) (hlen : c.length = h)
    (hfirstM : M.Adj u (c.getVert 1))
    (huw : G.Adj u w) (hw : w ∈ c.support) :
    w = c.getVert 1 ∨ w = c.reverse.getVert 1 := by
  obtain ⟨n,hn,hnle⟩ := Walk.mem_support_iff_exists_getVert.mp hw
  have hnpos : 0 < n := by
    by_contra hh
    have hn0 : n=0 := by omega
    have hwu : w=u := by simpa [hn0] using hn.symm
    exact huw.ne hwu.symm
  have hnlt : n < c.length := by
    by_contra hh
    have hne : n=c.length := by omega
    have hwu : w=u := by simpa [hne] using hn.symm
    exact huw.ne hwu.symm
  by_cases hn1 : n=1
  · exact Or.inl (by simpa [hn1] using hn.symm)
  by_cases hnlast : n=c.length-1
  · right
    simpa [Walk.getVert_reverse,hnlast] using hn.symm
  have hdrop : ¬ (c.drop n).Nil := by
    rw [← Walk.length_eq_zero_iff,Walk.drop_length]
    omega
  have happ : ((c.take n).append (c.drop n)).IsCycle := by simpa using hc
  have hpath : (c.take n).IsPath := happ.isPath_of_append_left hdrop
  let e : G.Walk (c.getVert n) u := (hn ▸ huw.symm).toWalk
  have hcycle : ((c.take n).append e).IsCycle := by
    apply mixed_cycle_append_of_endpoint_intersection (c.take n) e hpath
      (SimpleGraph.Adj.isPath_toWalk _) (by simp [Walk.take_length,Nat.min_eq_left hnle]; omega)
    intro z hzt hze
    have hz : z = c.getVert n ∨ z=u := by simpa [e] using hze
    exact hz.symm
  have hMedge : s(u,(c.take n).getVert 1) ∈ M.edgeSet := by
    change M.Adj u ((c.take n).getVert 1)
    simpa [Walk.take_getVert,Nat.min_eq_right hnpos] using hfirstM
  have hmixed : WalkUsesMatching M ((c.take n).append e) := by
    refine ⟨s(u,(c.take n).getVert 1),?_,hMedge⟩
    rw [Walk.edges_append]
    exact List.mem_append.mpr (Or.inl (first_edge_mem_walk_edges (c.take n)
      (by simp [Walk.take_length,Nat.min_eq_left hnle]; omega)))
  have hbound := hminimum u ((c.take n).append e) hcycle hmixed
  have hlen' : ((c.take n).append e).length = n+1 := by
    simp [e,Walk.length_append,Walk.take_length,Nat.min_eq_left hnle]
  omega

#print axioms neighbour_on_minimum_mixed_cycle
/-- Failure of a local MF bypass forces the mixed minimum to be even and
forces the same antipodal contact along the deleted geodesic. -/
theorem minimum_mixed_cycle_antipode_of_no_bypass
    {V : Type*} (G F M : SimpleGraph V) (hdecomp : G = F ⊔ M)
    (h : ℕ)
    (hminimum : ∀ (u : V) (c : G.Walk u u), c.IsCycle →
      WalkUsesMatching M c → h ≤ c.length)
    (hFodd : ∀ (u : V) (c : F.Walk u u), c.IsCycle → Odd c.length)
    {u v s t : V} (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hus : G.Adj u s) (hut : G.Adj u t) (hMs : M.Adj u s)
    (hsout : s ∉ p.support) (htout : t ∉ p.support)
    (hno : ¬ (G.induce {z | z ∉ p.support}).Reachable ⟨s,hsout⟩ ⟨t,htout⟩)
    (q : G.Walk s t) (hc : ((q.cons hus).concat hut.symm).IsCycle)
    (hlen : ((q.cons hus).concat hut.symm).length = h) :
    ∃ r, 2 ≤ r ∧ h = 2*r ∧ r ≤ p.length ∧
      ((q.cons hus).concat hut.symm).getVert r = p.getVert r ∧
      ∀ j, 0 < j → j < r → p.getVert j ∉ ((q.cons hus).concat hut.symm).support := by
  classical
  let c := (q.cons hus).concat hut.symm
  have htail : (q.concat hut.symm).IsPath := by
    simpa [c,Walk.concat_cons] using hc.isPath_tail
  have huq : u ∉ q.support := (Walk.concat_isPath_iff hut.symm).mp htail |>.2
  have hsub : q.IsSubwalk c := (q.isSubwalk_cons hus).concat hut.symm
  have hmeet : ∃ w, w ∈ q.support ∧ w ∈ p.support := by
    by_contra hh
    apply hno
    constructor
    exact q.induce {z | z ∉ p.support} (by intro z hz hpz; exact hh ⟨z,hz,hpz⟩)
  obtain ⟨w,hwq,hwp⟩ := hmeet
  obtain ⟨k,hk,hkle⟩ := Walk.mem_support_iff_exists_getVert.mp hwp
  have hkpos : 1 ≤ k := by
    by_contra hh
    have hk0 : k=0 := by omega
    have hwu : w=u := by simpa [hk0] using hk.symm
    exact huq (hwu ▸ hwq)
  have hex : ∃ i, 1 ≤ i ∧ i ≤ p.length ∧ p.getVert i ∈ c.support :=
    ⟨k,hkpos,hkle,hk ▸ hsub.support_subset hwq⟩
  let i := Nat.find hex
  have hi := Nat.find_spec hex
  have himin (j : ℕ) (hj : 0 < j) (hji : j < i) : p.getVert j ∉ c.support := by
    intro hjmem
    have hle := Nat.find_min' hex ⟨hj,by omega,hjmem⟩
    change i ≤ j at hle
    omega
  have hfirstM : M.Adj u (c.getVert 1) := by simpa [c,Walk.concat_cons] using hMs
  have hfirst : p.getVert 1 ∉ c.support := by
    intro hmem
    have hplen : 0 < p.length := by omega
    have hadj : G.Adj u (p.getVert 1) := by simpa using p.adj_getVert_succ hplen
    have hports := neighbour_on_minimum_mixed_cycle M h hminimum c hc hlen hfirstM hadj hmem
    have hcs : c.getVert 1=s := by simp [c,Walk.concat_cons]
    have hct : c.reverse.getVert 1=t := by simp [c,Walk.reverse_concat]
    rcases hports with he | he
    · exact hsout (hcs ▸ he ▸ p.getVert_mem_support 1)
    · exact htout (hct ▸ he ▸ p.getVert_mem_support 1)
  have hi2 : 2 ≤ i := by
    by_contra hh
    have hie : i=1 := by omega
    exact hfirst (hie ▸ hi.2.2)
  have hpiu : p.getVert i ≠ u := by
    intro he
    have hinj := (p.isPath_of_length_eq_dist hp).getVert_injOn
      (by change i ≤ p.length; exact hi.2.1)
      (by change 0 ≤ p.length; omega) (he.trans (by simp))
    omega
  obtain ⟨n,hn,hnle⟩ := Walk.mem_support_iff_exists_getVert.mp hi.2.2
  have hnpos : 0 < n := by
    by_contra hh
    have hn0 : n=0 := by omega
    exact hpiu (hn.symm.trans (by simp [hn0]))
  have hnlt : n < c.length := by
    by_contra hh
    have hne : n=c.length := by omega
    exact hpiu (hn.symm.trans (by simp [hne]))
  obtain ⟨hin,hhe⟩ := first_contact_minimum_mixed_cycle_is_antipodal
    G F M hdecomp h hminimum hFodd c hc hlen hfirstM p hp i hi2 hi.2.1 himin
    n hnpos hnlt hn.symm
  refine ⟨i,hi2,hhe,hi.2.1,?_,himin⟩
  change c.getVert i = p.getVert i
  exact (congrArg c.getVert hin).trans hn

#print axioms minimum_mixed_cycle_antipode_of_no_bypass
end GillibertGeodesicDeletion
