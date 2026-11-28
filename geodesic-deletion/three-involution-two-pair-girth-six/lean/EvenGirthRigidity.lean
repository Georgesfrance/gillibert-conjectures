import OddGirthBypass

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- At the exact half-girth radius, a geodesic leaving a set immediately
can only meet a shortest internal route on the radius boundary. -/
theorem geodesic_contact_radius_boundary {V : Type*}
    {G : SimpleGraph V} {u v w : V} (C : Set V) (r : ℕ)
    (hg : G.girth = 2*r) (p : G.Walk u v)
    (hp : p.length = G.dist u v) (hfirst : p.getVert 1 ∉ C)
    (i : ℕ) (hi : 1 ≤ i) (hile : i ≤ p.length)
    (hw : p.getVert i = w)
    (q : G.Walk u w) (hq : q.IsPath) (hql : q.length ≤ r)
    (hqC : ∀ z ∈ q.support, z ∈ C) :
    i = r ∧ q.length = r := by
  subst w
  have hshort := SimpleGraph.length_eq_dist_of_subwalk hp (p.isSubwalk_take i)
  have hdist := G.dist_le q
  have htlen : (p.take i).length = i := by simp [Walk.take_length,Nat.min_eq_left hile]
  have hilen : i ≤ q.length := by simpa only [htlen] using hshort.le.trans hdist
  have hnot : ¬ (p.take i).length + q.length < G.girth := by
    intro hlt
    have heq := paths_eq_of_sum_length_lt_girth
      ((p.take i).isPath_of_length_eq_dist hshort)
      hq hlt
    apply hfirst
    have hefirst : (p.take i).getVert 1 = p.getVert 1 := by
      rw [Walk.take_getVert,Nat.min_eq_right hi]
    rw [← hefirst,heq]
    exact hqC _ (q.getVert_mem_support 1)
  rw [htlen,hg] at hnot
  omega

/-- Every positive contact with a minimum even cycle is its antipode, at
exactly half the girth along the geodesic. No cubicity is needed. -/
theorem geodesic_contact_minimum_even_cycle {V : Type*}
    {G : SimpleGraph V} {u v : V} (c : G.Walk u u) (hc : c.IsCycle)
    (r : ℕ) (hlen : c.length = 2*r) (hmin : c.length = G.girth)
    (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hfirst : p.getVert 1 ∉ c.support)
    (i : ℕ) (hi : 1 ≤ i) (hile : i ≤ p.length)
    (hmem : p.getVert i ∈ c.support) :
    i = r ∧ p.getVert i = c.getVert r := by
  have hr : 0 < r := by have := hc.three_le_length; omega
  obtain ⟨n,hn,hnle⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
  have happ : ((c.take n).append (c.drop n)).IsCycle := by simpa using hc
  have hg : G.girth = 2*r := hmin.symm.trans hlen
  by_cases hnr : n ≤ r
  · have hdrop : ¬ (c.drop n).Nil := by
      rw [← Walk.length_eq_zero_iff,Walk.drop_length]
      omega
    have hq := happ.isPath_of_append_left hdrop
    have hqn : (c.take n).length = n := by simp [Walk.take_length,Nat.min_eq_left hnle]
    obtain ⟨hir,hqr⟩ := geodesic_contact_radius_boundary
      {z | z ∈ c.support} r hg p hp hfirst i hi hile hn.symm
      (c.take n) hq (by omega)
      (by intro z hz; exact (c.isSubwalk_take n).support_subset hz)
    have hne : n = r := by omega
    exact ⟨hir,hn.symm.trans (hne ▸ rfl)⟩
  · have htake : ¬ (c.take n).Nil := by
      rw [← Walk.length_eq_zero_iff,Walk.take_length,Nat.min_eq_left hnle]
      omega
    have hq := (happ.isPath_of_append_right htake).reverse
    have hql : (c.drop n).reverse.length = 2*r-n := by simp [Walk.length_reverse,Walk.drop_length,hlen]
    obtain ⟨hir,hqr⟩ := geodesic_contact_radius_boundary
      {z | z ∈ c.support} r hg p hp hfirst i hi hile hn.symm
      (c.drop n).reverse hq (by omega)
      (by intro z hz; exact (c.isSubwalk_drop n).support_subset (by simpa using hz))
    omega

#print axioms geodesic_contact_radius_boundary
#print axioms geodesic_contact_minimum_even_cycle
theorem even_cycle_short_route {V : Type*} {G : SimpleGraph V} {u w : V}
    (c : G.Walk u u) (hc : c.IsCycle) (r : ℕ) (hlen : c.length = 2*r)
    (hw : w ∈ c.support) :
    ∃ q : G.Walk u w, q.IsPath ∧ q.length ≤ r ∧
      (∀ z ∈ q.support, z ∈ c.support) ∧
      (0 < q.length → q.getVert 1 = c.getVert 1 ∨ q.getVert 1 = c.reverse.getVert 1) := by
  have hr : 0 < r := by have := hc.three_le_length; omega
  obtain ⟨n,rfl,hnle⟩ := Walk.mem_support_iff_exists_getVert.mp hw
  have happ : ((c.take n).append (c.drop n)).IsCycle := by simpa using hc
  by_cases hn : n ≤ r
  · have hdrop : ¬ (c.drop n).Nil := by
      rw [← Walk.length_eq_zero_iff,Walk.drop_length]
      omega
    refine ⟨c.take n,happ.isPath_of_append_left hdrop,?_,?_,?_⟩
    · simpa only [Walk.take_length,Nat.min_eq_left hnle] using hn
    · intro z hz
      exact (c.isSubwalk_take n).support_subset hz
    · intro hpos
      have hnpos : 1 ≤ n := by
        rw [Walk.take_length,Nat.min_eq_left hnle] at hpos
        omega
      left
      rw [Walk.take_getVert,Nat.min_eq_right hnpos]
  · have htake : ¬ (c.take n).Nil := by
      rw [← Walk.length_eq_zero_iff,Walk.take_length,Nat.min_eq_left hnle]
      omega
    refine ⟨(c.drop n).reverse,(happ.isPath_of_append_right htake).reverse,?_,?_,?_⟩
    · simp only [Walk.length_reverse,Walk.drop_length]
      omega
    · intro z hz
      have hzd : z ∈ (c.drop n).support := by simpa using hz
      exact (c.isSubwalk_drop n).support_subset hzd
    · intro hpos
      have hnlt : n < c.length := by
        simp only [Walk.length_reverse,Walk.drop_length] at hpos
        omega
      right
      simp only [Walk.getVert_reverse,Walk.drop_getVert,Walk.drop_length]
      congr 1
      omega

/-- A vertex on a minimum odd cycle adjacent to its root must be one of
the root's two cycle neighbours. -/
theorem neighbour_on_minimum_even_cycle {V : Type*} {G : SimpleGraph V} {u a : V}
    (c : G.Walk u u) (hc : c.IsCycle) (r : ℕ)
    (hlen : c.length = 2*r) (hmin : c.length = G.girth)
    (ha : G.Adj u a) (haC : a ∈ c.support) :
    a = c.getVert 1 ∨ a = c.reverse.getVert 1 := by
  obtain ⟨q,hq,hqr,_,hfirst⟩ := even_cycle_short_route c hc r hlen haC
  have hr : 2 ≤ r := by
    have hthree := hc.three_le_length
    omega
  have hsum : q.length+ha.toWalk.length < G.girth := by
    simp only [SimpleGraph.Adj.length_toWalk]
    omega
  have heq := paths_eq_of_sum_length_lt_girth hq ha.isPath_toWalk hsum
  have hpos : 0 < q.length := by rw [heq]; simp
  simpa [heq] using hfirst hpos


#print axioms neighbour_on_minimum_even_cycle
/-- Failure of a local bypass forces every minimum even cycle through the
surviving pair to have the same antipode on the original geodesic. -/
theorem minimum_even_cycle_antipode_of_no_bypass {V : Type*}
    {G : SimpleGraph V} {u v s t : V}
    (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hus : G.Adj u s) (hut : G.Adj u t)
    (hsout : s ∉ p.support) (htout : t ∉ p.support)
    (hno : ¬ (G.induce {z | z ∉ p.support}).Reachable
      ⟨s,hsout⟩ ⟨t,htout⟩)
    (q : G.Walk s t)
    (hc : ((q.cons hus).concat hut.symm).IsCycle)
    (r : ℕ) (hlen : ((q.cons hus).concat hut.symm).length = 2*r)
    (hmin : ((q.cons hus).concat hut.symm).length = G.girth) :
    r ≤ p.length ∧
      ((q.cons hus).concat hut.symm).getVert r = p.getVert r ∧
      ∀ i, 0 < i → i < r →
        p.getVert i ∉ ((q.cons hus).concat hut.symm).support := by
  let c := (q.cons hus).concat hut.symm
  have htail : (q.concat hut.symm).IsPath := by
    simpa [c,Walk.concat_cons] using hc.isPath_tail
  have huq : u ∉ q.support := (Walk.concat_isPath_iff hut.symm).mp htail |>.2
  have hsub : q.IsSubwalk c := (q.isSubwalk_cons hus).concat hut.symm
  have hmeet : ∃ w, w ∈ q.support ∧ w ∈ p.support := by
    by_contra h
    apply hno
    constructor
    exact q.induce {z | z ∉ p.support} (by
      intro z hz hpz
      exact h ⟨z,hz,hpz⟩)
  obtain ⟨w,hwq,hwp⟩ := hmeet
  obtain ⟨i,hi,hip⟩ := Walk.mem_support_iff_exists_getVert.mp hwp
  have hipos : 1 ≤ i := by
    by_contra h
    have hi0 : i = 0 := by omega
    have hwu : w = u := by simpa [hi0] using hi.symm
    exact huq (hwu ▸ hwq)
  have hplen : 0 < p.length := by omega
  have hfirstadj : G.Adj u (p.getVert 1) := by
    simpa using p.adj_getVert_succ hplen
  have hfirst : p.getVert 1 ∉ c.support := by
    intro hmem
    have hports := neighbour_on_minimum_even_cycle c hc r hlen hmin hfirstadj hmem
    have hcs : c.getVert 1 = s := by simp [c,Walk.concat_cons]
    have hct : c.reverse.getVert 1 = t := by
      simp only [c,Walk.reverse_concat,Walk.getVert_cons_succ,Walk.getVert_zero]
    rcases hports with h | h
    · exact hsout (hcs ▸ h ▸ p.getVert_mem_support 1)
    · exact htout (hct ▸ h ▸ p.getVert_mem_support 1)
  have hmem : p.getVert i ∈ c.support := hi ▸ hsub.support_subset hwq
  obtain ⟨hir,hanti⟩ := geodesic_contact_minimum_even_cycle
    c hc r hlen hmin p hp hfirst i hipos hip hmem
  refine ⟨by omega,?_,?_⟩
  · change c.getVert r = p.getVert r
    simpa only [hir] using hanti.symm
  · intro j hj hjr hjmem
    obtain ⟨hjr',_⟩ := geodesic_contact_minimum_even_cycle
      c hc r hlen hmin p hp hfirst j hj (by omega) hjmem
    omega

#print axioms minimum_even_cycle_antipode_of_no_bypass
end GillibertGeodesicDeletion
