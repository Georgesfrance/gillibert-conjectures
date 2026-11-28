import SquareBypass

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Two different paths with the same endpoints would contain a cycle no
longer than their combined lengths. -/
theorem paths_eq_of_sum_length_lt_girth {V : Type*} {G : SimpleGraph V}
    {u v : V} {p q : G.Walk u v} (hp : p.IsPath) (hq : q.IsPath)
    (hl : p.length+q.length < G.girth) : p = q := by
  by_contra hne
  obtain ⟨w,_,_,c,hc,hcl⟩ := hp.exists_isCycle_length_le_add_of_ne hq hne
  have hg := G.girth_le_length hc
  omega

/-- A shortest walk leaving a set immediately cannot return if that set
has short internal routes from the start and twice their radius is below
the girth. A minimum odd cycle is the motivating application. -/
theorem geodesic_no_return_to_short_radius_set {V : Type*}
    {G : SimpleGraph V} {u v : V} (C : Set V) (r : ℕ)
    (hg : 2*r < G.girth)
    (hroutes : ∀ w ∈ C, ∃ q : G.Walk u w, q.IsPath ∧ q.length ≤ r ∧
      ∀ z ∈ q.support, z ∈ C)
    (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hfirst : p.getVert 1 ∉ C) :
    ∀ i, 1 ≤ i → i ≤ p.length → p.getVert i ∉ C := by
  intro i hi hilen hw
  obtain ⟨q,hq,hqr,hqC⟩ := hroutes (p.getVert i) hw
  have hshort := SimpleGraph.length_eq_dist_of_subwalk hp (p.isSubwalk_take i)
  have hdist := G.dist_le q
  have hslen : (p.take i).length ≤ q.length := by omega
  have hsum : (p.take i).length+q.length < G.girth := by omega
  have heq := paths_eq_of_sum_length_lt_girth ((p.take i).isPath_of_length_eq_dist hshort) hq hsum
  have hefirst : (p.take i).getVert 1 = p.getVert 1 := by
    rw [Walk.take_getVert,Nat.min_eq_right hi]
  apply hfirst
  rw [← hefirst,heq]
  exact hqC (q.getVert 1) (q.getVert_mem_support 1)

#print axioms paths_eq_of_sum_length_lt_girth
#print axioms geodesic_no_return_to_short_radius_set

/-- Local short convex bypass sets suffice for deletion of every geodesic.
Minimum odd cycles through each pair of incident edges provide such sets. -/
theorem hasGeodesicDeletion_of_short_neighbour_bypasses {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hdeg : ∀ u, 2 ≤ G.degree u)
    (hbypass : ∀ u s t (hus : G.Adj u s) (hut : G.Adj u t), s ≠ t →
      ∃ (r : ℕ) (C : Set V) (hs : s ∈ C) (ht : t ∈ C),
        2*r < G.girth ∧
        (∀ a, G.Adj u a → a ∈ C → a=s ∨ a=t) ∧
        (∀ w ∈ C, ∃ q : G.Walk u w, q.IsPath ∧ q.length ≤ r ∧
          ∀ z ∈ q.support, z ∈ C) ∧
        (G.induce {z | z ∈ C ∧ z ≠ u}).Reachable
          ⟨s,hs,hus.ne.symm⟩ ⟨t,ht,hut.ne.symm⟩) :
    HasGeodesicDeletion G := by
  classical
  apply hasGeodesicDeletion_of_local_bypass G hG
  intro u v p hp
  let N := G.neighborFinset u \ p.support.toFinset
  have hn : 0 < N.card := by
    change 0 < (G.neighborFinset u \ p.support.toFinset).card
    have hd := hdeg u
    have hc := surviving_neighbours_card_ge_degree_sub_one p hp
    omega
  obtain ⟨s,hs⟩ := Finset.card_pos.mp hn
  have hus : G.Adj u s := (G.mem_neighborFinset u s).mp (Finset.mem_sdiff.mp hs).1
  have houts : s ∉ p.support := fun h => (Finset.mem_sdiff.mp hs).2 (List.mem_toFinset.mpr h)
  refine ⟨⟨s,houts⟩,?_⟩
  intro t hut
  by_cases hst : s = t.val
  · subst s
    exact .refl _
  obtain ⟨r,C,hsC,htC,hg,hneigh,hroutes,hreach⟩ := hbypass u s t.val hus hut hst
  have hCout : ∀ z, z ∈ C → z ≠ u → z ∉ p.support := by
    intro z hzC hzu hzp
    by_cases hplen : p.length = 0
    · have hsup : p.support = [u] := by
        exact Walk.nil_iff_support_eq.mp (Walk.length_eq_zero_iff.mp hplen)
      exact hzu (List.mem_singleton.mp (hsup ▸ hzp))
    · have hfirstadj : G.Adj u (p.getVert 1) := by
        simpa using p.adj_getVert_succ (by omega : 0 < p.length)
      have hfirstC : p.getVert 1 ∉ C := by
        intro hc
        rcases hneigh (p.getVert 1) hfirstadj hc with he | he
        · exact houts (he ▸ p.getVert_mem_support 1)
        · exact t.property (he ▸ p.getVert_mem_support 1)
      obtain ⟨i,hi,hilen⟩ := Walk.mem_support_iff_exists_getVert.mp hzp
      have hipos : 1 ≤ i := by
        by_contra h
        have hi0 : i = 0 := by omega
        exact hzu (by simpa [hi0] using hi.symm)
      exact geodesic_no_return_to_short_radius_set C r hg hroutes p hp hfirstC
        i hipos hilen (hi ▸ hzC)
  let f : G.induce {z | z ∈ C ∧ z ≠ u} →g G.induce {z | z ∉ p.support} :=
    { toFun := fun z => ⟨z.val,hCout z.val z.property.1 z.property.2⟩
      map_rel' := by intro a b hab; exact hab }
  exact hreach.map f

#print axioms hasGeodesicDeletion_of_short_neighbour_bypasses

/-- On an odd cycle, one of the two arcs to any vertex has length at most
half the cycle length. Its first edge is one of the two cycle directions. -/
theorem odd_cycle_short_route {V : Type*} {G : SimpleGraph V} {u w : V}
    (c : G.Walk u u) (hc : c.IsCycle) (r : ℕ) (hlen : c.length = 2*r+1)
    (hw : w ∈ c.support) :
    ∃ q : G.Walk u w, q.IsPath ∧ q.length ≤ r ∧
      (∀ z ∈ q.support, z ∈ c.support) ∧
      (0 < q.length → q.getVert 1 = c.getVert 1 ∨ q.getVert 1 = c.reverse.getVert 1) := by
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
theorem neighbour_on_minimum_odd_cycle {V : Type*} {G : SimpleGraph V} {u a : V}
    (c : G.Walk u u) (hc : c.IsCycle) (r : ℕ)
    (hlen : c.length = 2*r+1) (hmin : c.length = G.girth)
    (ha : G.Adj u a) (haC : a ∈ c.support) :
    a = c.getVert 1 ∨ a = c.reverse.getVert 1 := by
  obtain ⟨q,hq,hqr,_,hfirst⟩ := odd_cycle_short_route c hc r hlen haC
  have hr : 1 ≤ r := by
    have hthree := hc.three_le_length
    omega
  have hsum : q.length+ha.toWalk.length < G.girth := by
    simp only [SimpleGraph.Adj.length_toWalk]
    omega
  have heq := paths_eq_of_sum_length_lt_girth hq ha.isPath_toWalk hsum
  have hpos : 0 < q.length := by rw [heq]; simp
  simpa [heq] using hfirst hpos

#print axioms odd_cycle_short_route
#print axioms neighbour_on_minimum_odd_cycle

/-- If each pair of incident edges lies on a minimum odd cycle, every
geodesic is nonseparating. This needs neither Cayley structure nor a
diameter bound. Cubic arc-transitive graphs of odd girth supply the cycles. -/
theorem hasGeodesicDeletion_of_minimum_odd_cycles_through_two_arcs
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hdeg : ∀ u, 2 ≤ G.degree u)
    (hcycles : ∀ u s t (hus : G.Adj u s) (hut : G.Adj u t), s ≠ t →
      ∃ (r : ℕ) (q : G.Walk s t),
        ((q.cons hus).concat hut.symm).IsCycle ∧
        ((q.cons hus).concat hut.symm).length = 2*r+1 ∧
        ((q.cons hus).concat hut.symm).length = G.girth) :
    HasGeodesicDeletion G := by
  apply hasGeodesicDeletion_of_short_neighbour_bypasses G hG hdeg
  intro u s t hus hut hst
  obtain ⟨r,q,hcyc,hlen,hmin⟩ := hcycles u s t hus hut hst
  let c := (q.cons hus).concat hut.symm
  let C : Set V := {z | z ∈ c.support}
  have hsub : q.IsSubwalk c := (q.isSubwalk_cons hus).concat hut.symm
  have hsC : s ∈ C := hsub.support_subset q.start_mem_support
  have htC : t ∈ C := hsub.support_subset q.end_mem_support
  have htail : (q.concat hut.symm).IsPath := by
    simpa [c,Walk.concat_cons] using hcyc.isPath_tail
  have huq : u ∉ q.support := (Walk.concat_isPath_iff hut.symm).mp htail |>.2
  refine ⟨r,C,hsC,htC,?_,?_,?_,?_⟩
  · omega
  · intro a ha haC
    have hcports := neighbour_on_minimum_odd_cycle c hcyc r hlen hmin ha haC
    have hfirst : c.getVert 1 = s := by simp [c,Walk.concat_cons]
    have hlast : c.reverse.getVert 1 = t := by
      simp only [c,Walk.reverse_concat,Walk.getVert_cons_succ,Walk.getVert_zero]
    simpa only [hfirst,hlast] using hcports
  · intro w hw
    obtain ⟨p,hp,hpr,hpC,_⟩ := odd_cycle_short_route c hcyc r hlen hw
    exact ⟨p,hp,hpr,hpC⟩
  · constructor
    exact q.induce {z | z ∈ C ∧ z ≠ u} (by
      intro z hz
      exact ⟨hsub.support_subset hz,fun he => huq (he ▸ hz)⟩)

#print axioms hasGeodesicDeletion_of_minimum_odd_cycles_through_two_arcs
end GillibertGeodesicDeletion
