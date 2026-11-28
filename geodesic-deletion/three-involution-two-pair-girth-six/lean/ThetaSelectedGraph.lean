import MixedCycleTheta

namespace GillibertGeodesicDeletion
open SimpleGraph

def thetaSpanningGraph {V : Type*} {G : SimpleGraph V} {u z : V}
    (a b c : G.Walk u z) : SimpleGraph V :=
  (a.toSubgraph ⊔ b.toSubgraph ⊔ c.toSubgraph).spanningCoe

theorem thetaSpanningGraph_le {V : Type*} {G : SimpleGraph V} {u z : V}
    (a b c : G.Walk u z) : thetaSpanningGraph a b c ≤ G :=
  Subgraph.spanningCoe_le _

theorem thetaSpanningGraph_neighborSet {V : Type*} {G : SimpleGraph V} {u z : V}
    (a b c : G.Walk u z) (x : V) :
    (thetaSpanningGraph a b c).neighborSet x =
      a.toSubgraph.neighborSet x ∪ b.toSubgraph.neighborSet x ∪ c.toSubgraph.neighborSet x := rfl

private theorem support_intersection_of_cycle_append_reverse
    {V : Type*} {G : SimpleGraph V} {u z w : V}
    (a b : G.Walk u z) (hc : (a.append b.reverse).IsCycle)
    (hwa : w ∈ a.support) (hwb : w ∈ b.support) : w=u ∨ w=z := by
  have hdisj : a.support.tail.Disjoint b.reverse.support.tail := by
    have hh := (Walk.isCycle_def _).mp hc |>.2.2
    rw [Walk.tail_support_append] at hh
    apply List.disjoint_left.mpr
    intro w hwa hwb
    exact (List.nodup_append.mp hh).2.2 w hwa w hwb rfl
  by_cases hwu : w=u
  · exact Or.inl hwu
  by_cases hwz : w=z
  · exact Or.inr hwz
  have hwa' : w ∈ a.support.tail := by
    rw [← a.cons_tail_support] at hwa
    exact (List.mem_cons.mp hwa).resolve_left hwu
  have hwb' : w ∈ b.reverse.support.tail := by
    have hwbr : w ∈ b.reverse.support := by simpa using hwb
    rw [← b.reverse.cons_tail_support] at hwbr
    exact (List.mem_cons.mp hwbr).resolve_left hwz
  exact False.elim (List.disjoint_left.mp hdisj hwa' hwb')

private theorem neighbourSet_walk_empty_of_not_support
    {V : Type*} {G : SimpleGraph V} {u z x : V}
    (p : G.Walk u z) (hx : x ∉ p.support) : p.toSubgraph.neighborSet x = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro y hy
  exact hx (p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert hy))

/-- Each internal vertex of an equal-arm theta sees precisely its two
neighbours on its own arm in the spanning selected graph. -/
theorem thetaSpanningGraph_neighborSet_internal
    {V : Type*} {G : SimpleGraph V} {u z : V}
    (r : ℕ) (hr : 2 ≤ r) (a b c : G.Walk u z)
    (ha : a.length=r) (hb : b.length=r) (hc : c.length=r)
    (hab : (a.append b.reverse).IsCycle)
    (hac : (a.append c.reverse).IsCycle)
    (i : ℕ) (hi : 0 < i) (hir : i < r) :
    (thetaSpanningGraph a b c).neighborSet (a.getVert i) =
      {a.getVert (i-1),a.getVert (i+1)} := by
  have hbn : ¬ b.reverse.Nil := by
    rw [← Walk.length_eq_zero_iff,Walk.length_reverse,hb]
    omega
  have hap : a.IsPath := hab.isPath_of_append_left hbn
  have hne0 : a.getVert i ≠ u := by
    intro he
    have hh := hap.getVert_injOn (by change i ≤ a.length; omega)
      (by change 0 ≤ a.length; omega) (he.trans (by simp))
    omega
  have hnez : a.getVert i ≠ z := by
    intro he
    have hh := hap.getVert_injOn (by change i ≤ a.length; omega)
      (by change a.length ≤ a.length; omega) (he.trans (by simp))
    omega
  have hnotb : a.getVert i ∉ b.support := by
    intro hw
    exact (support_intersection_of_cycle_append_reverse a b hab (a.getVert_mem_support i) hw).elim hne0 hnez
  have hnotc : a.getVert i ∉ c.support := by
    intro hw
    exact (support_intersection_of_cycle_append_reverse a c hac (a.getVert_mem_support i) hw).elim hne0 hnez
  rw [thetaSpanningGraph_neighborSet,
    neighbourSet_walk_empty_of_not_support b hnotb,
    neighbourSet_walk_empty_of_not_support c hnotc,Set.union_empty,Set.union_empty]
  exact hap.neighborSet_toSubgraph_internal (by omega) (by omega)

/-- The selected graph has the three arm directions as its root neighbours. -/
theorem thetaSpanningGraph_neighborSet_start
    {V : Type*} {G : SimpleGraph V} {u z : V}
    (r : ℕ) (hr : 2 ≤ r) (a b c : G.Walk u z)
    (ha : a.length=r) (hb : b.length=r) (hc : c.length=r)
    (hab : (a.append b.reverse).IsCycle)
    (hac : (a.append c.reverse).IsCycle) :
    (thetaSpanningGraph a b c).neighborSet u = {a.snd,b.snd,c.snd} := by
  have han : ¬ a.Nil := by rw [← Walk.length_eq_zero_iff,ha]; omega
  have hbn : ¬ b.Nil := by rw [← Walk.length_eq_zero_iff,hb]; omega
  have hcn : ¬ c.Nil := by rw [← Walk.length_eq_zero_iff,hc]; omega
  have hap : a.IsPath := hab.isPath_of_append_left (by simpa using hbn)
  have hbp : b.IsPath := by
    have hh := hab.isPath_of_append_right han
    simpa using hh.reverse
  have hcp : c.IsPath := by
    have hh := hac.isPath_of_append_right han
    simpa using hh.reverse
  rw [thetaSpanningGraph_neighborSet,
    hap.neighborSet_toSubgraph_startpoint han,
    hbp.neighborSet_toSubgraph_startpoint hbn,
    hcp.neighborSet_toSubgraph_startpoint hcn]
  ext x
  simp only [Set.mem_union,Set.mem_singleton_iff,Set.mem_insert_iff]
  tauto

#print axioms thetaSpanningGraph_neighborSet_internal
#print axioms thetaSpanningGraph_neighborSet_start
theorem thetaSpanningGraph_swap_left {V : Type*} {G : SimpleGraph V} {u z : V}
    (a b c : G.Walk u z) : thetaSpanningGraph a b c = thetaSpanningGraph b a c := by
  ext x y
  change ((a.toSubgraph.Adj x y ∨ b.toSubgraph.Adj x y) ∨ c.toSubgraph.Adj x y) ↔
    ((b.toSubgraph.Adj x y ∨ a.toSubgraph.Adj x y) ∨ c.toSubgraph.Adj x y)
  tauto

theorem thetaSpanningGraph_rotate_right {V : Type*} {G : SimpleGraph V} {u z : V}
    (a b c : G.Walk u z) : thetaSpanningGraph a b c = thetaSpanningGraph c a b := by
  ext x y
  change ((a.toSubgraph.Adj x y ∨ b.toSubgraph.Adj x y) ∨ c.toSubgraph.Adj x y) ↔
    ((c.toSubgraph.Adj x y ∨ a.toSubgraph.Adj x y) ∨ b.toSubgraph.Adj x y)
  tauto

/-- A non-root selected vertex carrying a symmetric neighbour-pair
predicate gives precisely the arm/index witness required by orbit rigidity. -/
theorem theta_predicate_witness_of_selected_neighbour_pair
    {V : Type*} {G : SimpleGraph V} {u z : V}
    (r : ℕ) (hr : 2 ≤ r) (a b c : G.Walk u z)
    (ha : a.length=r) (hb : b.length=r) (hc : c.length=r)
    (hab : (a.append b.reverse).IsCycle)
    (hac : (a.append c.reverse).IsCycle)
    (hbc : (b.append c.reverse).IsCycle)
    (P : V → V → V → Prop) (hPsym : ∀ x s t, P x s t → P x t s)
    (x s t : V) (hxu : x ≠ u) (hxz : x ≠ z)
    (hxs : (thetaSpanningGraph a b c).Adj x s)
    (hxt : (thetaSpanningGraph a b c).Adj x t) (hst : s ≠ t) (hP : P x s t) :
    ∃ i, 0 < i ∧ i < r ∧
      (P (a.getVert i) (a.getVert (i+1)) (a.getVert (i-1)) ∨
       P (b.getVert i) (b.getVert (i+1)) (b.getVert (i-1)) ∨
       P (c.getVert i) (c.getVert (i+1)) (c.getVert (i-1))) := by
  have han : ¬ a.Nil := by rw [← Walk.length_eq_zero_iff,ha]; omega
  have hbn : ¬ b.Nil := by rw [← Walk.length_eq_zero_iff,hb]; omega
  have hap : a.IsPath := hab.isPath_of_append_left (by simpa using hbn)
  have hbp : b.IsPath := by simpa using (hab.isPath_of_append_right han).reverse
  have hcp : c.IsPath := by simpa using (hac.isPath_of_append_right han).reverse
  have hba : (b.append a.reverse).IsCycle := by simpa [Walk.reverse_append] using hab.reverse
  have hca : (c.append a.reverse).IsCycle := by simpa [Walk.reverse_append] using hac.reverse
  have hcb : (c.append b.reverse).IsCycle := by simpa [Walk.reverse_append] using hbc.reverse
  have select (p : G.Walk u z) (hp : p.IsPath) (hplen : p.length=r)
      (hx : x ∈ p.support)
      (hneigh : ∀ i, 0 < i → i < r →
        (thetaSpanningGraph a b c).neighborSet (p.getVert i) =
          {p.getVert (i-1),p.getVert (i+1)}) :
      ∃ i, 0 < i ∧ i < r ∧ P (p.getVert i) (p.getVert (i+1)) (p.getVert (i-1)) := by
    obtain ⟨i,hi,hile⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    have hipos : 0 < i := by
      by_contra hh
      have hie : i=0 := by omega
      exact hxu (by simpa [hie] using hi.symm)
    have hir : i < r := by
      by_contra hh
      have hie : i=p.length := by omega
      exact hxz (by simpa [hie] using hi.symm)
    have hns := hneigh i hipos hir
    have hs : s=p.getVert (i-1) ∨ s=p.getVert (i+1) := by
      have hh : s ∈ (thetaSpanningGraph a b c).neighborSet (p.getVert i) := by
        change (thetaSpanningGraph a b c).Adj (p.getVert i) s
        simpa only [hi] using hxs
      simpa only [hns,Set.mem_insert_iff,Set.mem_singleton_iff] using hh
    have ht : t=p.getVert (i-1) ∨ t=p.getVert (i+1) := by
      have hh : t ∈ (thetaSpanningGraph a b c).neighborSet (p.getVert i) := by
        change (thetaSpanningGraph a b c).Adj (p.getVert i) t
        simpa only [hi] using hxt
      simpa only [hns,Set.mem_insert_iff,Set.mem_singleton_iff] using hh
    have hPi : P (p.getVert i) s t := by simpa only [hi] using hP
    refine ⟨i,hipos,hir,?_⟩
    rcases hs with hs | hs <;> rcases ht with ht | ht
    · exact False.elim (hst (hs.trans ht.symm))
    · exact hPsym _ _ _ (by simpa only [hs,ht] using hPi)
    · simpa only [hs,ht] using hPi
    · exact False.elim (hst (hs.trans ht.symm))
  have hxs0 := hxs
  change (a.toSubgraph.Adj x s ∨ b.toSubgraph.Adj x s) ∨ c.toSubgraph.Adj x s at hxs
  rcases hxs with (hxa | hxb) | hxc
  · obtain ⟨i,hi,hir,hPi⟩ := select a hap ha (a.mem_verts_toSubgraph.mp (a.toSubgraph.edge_vert hxa))
      (thetaSpanningGraph_neighborSet_internal r hr a b c ha hb hc hab hac)
    exact ⟨i,hi,hir,Or.inl hPi⟩
  · have hneigh (i : ℕ) (hi : 0 < i) (hir : i < r) :=
      thetaSpanningGraph_neighborSet_internal r hr b a c hb ha hc hba hbc i hi hir
    obtain ⟨i,hi,hir,hPi⟩ := select b hbp hb (b.mem_verts_toSubgraph.mp (b.toSubgraph.edge_vert hxb))
      (by intro i hi hir; rw [thetaSpanningGraph_swap_left]; exact hneigh i hi hir)
    exact ⟨i,hi,hir,Or.inr (Or.inl hPi)⟩
  · have hneigh (i : ℕ) (hi : 0 < i) (hir : i < r) :=
      thetaSpanningGraph_neighborSet_internal r hr c a b hc ha hb hca hcb i hi hir
    obtain ⟨i,hi,hir,hPi⟩ := select c hcp hc (c.mem_verts_toSubgraph.mp (c.toSubgraph.edge_vert hxc))
      (by intro i hi hir; rw [thetaSpanningGraph_rotate_right]; exact hneigh i hi hir)
    exact ⟨i,hi,hir,Or.inr (Or.inr hPi)⟩

#print axioms theta_predicate_witness_of_selected_neighbour_pair
private theorem first_directions_ne_of_theta_cycle
    {V : Type*} {G : SimpleGraph V} {u z : V}
    (r : ℕ) (hr : 2 ≤ r) (a b : G.Walk u z)
    (ha : a.length=r) (hb : b.length=r) (hab : (a.append b.reverse).IsCycle) :
    a.snd ≠ b.snd := by
  have hfirst : (a.append b.reverse).snd = a.snd := by
    change (a.append b.reverse).getVert 1 = a.getVert 1
    rw [Walk.getVert_append,if_pos (by omega)]
  have hlast : (a.append b.reverse).penultimate = b.snd := by
    change (a.append b.reverse).getVert ((a.append b.reverse).length-1) = b.getVert 1
    rw [Walk.getVert_append,if_neg (by simp only [Walk.length_append,Walk.length_reverse,ha,hb]; omega)]
    simp only [Walk.length_append,Walk.length_reverse,ha,hb,Walk.getVert_reverse]
    congr 1
    omega
  simpa only [hfirst,hlast] using hab.snd_ne_penultimate

/-- In an ambient cubic graph, the selected theta retains ALL neighbours
of its start root, as required by the orientation-balance argument. -/
theorem thetaSpanningGraph_neighborSet_start_eq_ambient
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u z : V}
    (r : ℕ) (hr : 2 ≤ r) (a b c : G.Walk u z)
    (ha : a.length=r) (hb : b.length=r) (hc : c.length=r)
    (hab : (a.append b.reverse).IsCycle)
    (hac : (a.append c.reverse).IsCycle)
    (hbc : (b.append c.reverse).IsCycle) (hdeg : G.degree u=3) :
    (thetaSpanningGraph a b c).neighborSet u = G.neighborSet u := by
  classical
  have hneab := first_directions_ne_of_theta_cycle r hr a b ha hb hab
  have hneac := first_directions_ne_of_theta_cycle r hr a c ha hc hac
  have hnebc := first_directions_ne_of_theta_cycle r hr b c hb hc hbc
  have hsub : ({a.snd,b.snd,c.snd} : Finset V) ⊆ G.neighborFinset u := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact (G.mem_neighborFinset u a.snd).mpr (by simpa using a.adj_getVert_succ (by omega : 0 < a.length))
    · exact (G.mem_neighborFinset u b.snd).mpr (by simpa using b.adj_getVert_succ (by omega : 0 < b.length))
    · exact (G.mem_neighborFinset u c.snd).mpr (by simpa using c.adj_getVert_succ (by omega : 0 < c.length))
  have hcard : ({a.snd,b.snd,c.snd} : Finset V).card=3 := by simp [hneab,hneac,hnebc]
  have heq : ({a.snd,b.snd,c.snd} : Finset V) = G.neighborFinset u :=
    Finset.eq_of_subset_of_card_le hsub (by simp [hdeg,hcard])
  rw [thetaSpanningGraph_neighborSet_start r hr a b c ha hb hc hab hac]
  ext x
  change (x ∈ ({a.snd,b.snd,c.snd} : Set V)) ↔ G.Adj u x
  rw [← G.mem_neighborFinset,← heq]
  simp

/-- The corresponding ambient-neighbour equality holds at the end root. -/
theorem thetaSpanningGraph_neighborSet_end_eq_ambient
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u z : V}
    (r : ℕ) (hr : 2 ≤ r) (a b c : G.Walk u z)
    (ha : a.length=r) (hb : b.length=r) (hc : c.length=r)
    (hab : (a.append b.reverse).IsCycle)
    (hac : (a.append c.reverse).IsCycle)
    (hbc : (b.append c.reverse).IsCycle) (hdeg : G.degree z=3) :
    (thetaSpanningGraph a b c).neighborSet z = G.neighborSet z := by
  have hab' : (a.reverse.append b.reverse.reverse).IsCycle := by
    simpa using (isCycle_append_comm b a.reverse).mp (by simpa [Walk.reverse_append] using hab.reverse)
  have hac' : (a.reverse.append c.reverse.reverse).IsCycle := by
    simpa using (isCycle_append_comm c a.reverse).mp (by simpa [Walk.reverse_append] using hac.reverse)
  have hbc' : (b.reverse.append c.reverse.reverse).IsCycle := by
    simpa using (isCycle_append_comm c b.reverse).mp (by simpa [Walk.reverse_append] using hbc.reverse)
  have hh := thetaSpanningGraph_neighborSet_start_eq_ambient r hr a.reverse b.reverse c.reverse
    (by simpa using ha) (by simpa using hb) (by simpa using hc) hab' hac' hbc' hdeg
  simpa [thetaSpanningGraph] using hh

#print axioms thetaSpanningGraph_neighborSet_start_eq_ambient
#print axioms thetaSpanningGraph_neighborSet_end_eq_ambient
/-- Every selected non-root incident vertex has exactly two distinct
selected neighbours. -/
theorem thetaSpanningGraph_nonroot_neighborSet_pair
    {V : Type*} {G : SimpleGraph V} {u z : V}
    (r : ℕ) (hr : 2 ≤ r) (a b c : G.Walk u z)
    (ha : a.length=r) (hb : b.length=r) (hc : c.length=r)
    (hab : (a.append b.reverse).IsCycle)
    (hac : (a.append c.reverse).IsCycle)
    (hbc : (b.append c.reverse).IsCycle)
    (x y : V) (hxu : x ≠ u) (hxz : x ≠ z)
    (hxy : (thetaSpanningGraph a b c).Adj x y) :
    ∃ s t, s ≠ t ∧ (thetaSpanningGraph a b c).neighborSet x = {s,t} := by
  have han : ¬ a.Nil := by rw [← Walk.length_eq_zero_iff,ha]; omega
  have hbn : ¬ b.Nil := by rw [← Walk.length_eq_zero_iff,hb]; omega
  have hap : a.IsPath := hab.isPath_of_append_left (by simpa using hbn)
  have hbp : b.IsPath := by simpa using (hab.isPath_of_append_right han).reverse
  have hcp : c.IsPath := by simpa using (hac.isPath_of_append_right han).reverse
  have hba : (b.append a.reverse).IsCycle := by simpa [Walk.reverse_append] using hab.reverse
  have hca : (c.append a.reverse).IsCycle := by simpa [Walk.reverse_append] using hac.reverse
  have hcb : (c.append b.reverse).IsCycle := by simpa [Walk.reverse_append] using hbc.reverse
  have pick (p : G.Walk u z) (hp : p.IsPath) (hplen : p.length=r)
      (hx : x ∈ p.support)
      (hneigh : ∀ i, 0 < i → i < r →
        (thetaSpanningGraph a b c).neighborSet (p.getVert i) =
          {p.getVert (i-1),p.getVert (i+1)}) :
      ∃ s t, s ≠ t ∧ (thetaSpanningGraph a b c).neighborSet x = {s,t} := by
    obtain ⟨i,hi,hile⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    have hipos : 0 < i := by
      by_contra hh
      have hie : i=0 := by omega
      exact hxu (by simpa [hie] using hi.symm)
    have hir : i < r := by
      by_contra hh
      have hie : i=p.length := by omega
      exact hxz (by simpa [hie] using hi.symm)
    refine ⟨p.getVert (i-1),p.getVert (i+1),?_,?_⟩
    · intro he
      have hinj := hp.getVert_injOn (by change i-1 ≤ p.length; omega)
        (by change i+1 ≤ p.length; omega) he
      omega
    · simpa only [hi] using hneigh i hipos hir
  change (a.toSubgraph.Adj x y ∨ b.toSubgraph.Adj x y) ∨ c.toSubgraph.Adj x y at hxy
  rcases hxy with (hxa | hxb) | hxc
  · exact pick a hap ha (a.mem_verts_toSubgraph.mp (a.toSubgraph.edge_vert hxa))
      (thetaSpanningGraph_neighborSet_internal r hr a b c ha hb hc hab hac)
  · exact pick b hbp hb (b.mem_verts_toSubgraph.mp (b.toSubgraph.edge_vert hxb))
      (by intro i hi hir; rw [thetaSpanningGraph_swap_left]; exact thetaSpanningGraph_neighborSet_internal r hr b a c hb ha hc hba hbc i hi hir)
  · exact pick c hcp hc (c.mem_verts_toSubgraph.mp (c.toSubgraph.edge_vert hxc))
      (by intro i hi hir; rw [thetaSpanningGraph_rotate_right]; exact thetaSpanningGraph_neighborSet_internal r hr c a b hc ha hb hca hcb i hi hir)

/-- The two roots of a genuine equal-arm theta are not adjacent in its
selected graph when every arm has length at least two. -/
theorem thetaSpanningGraph_not_adj_roots
    {V : Type*} {G : SimpleGraph V} {u z : V}
    (r : ℕ) (hr : 2 ≤ r) (a b c : G.Walk u z)
    (ha : a.length=r) (hb : b.length=r) (hc : c.length=r)
    (hab : (a.append b.reverse).IsCycle)
    (hac : (a.append c.reverse).IsCycle) :
    ¬ (thetaSpanningGraph a b c).Adj u z := by
  have han : ¬ a.Nil := by rw [← Walk.length_eq_zero_iff,ha]; omega
  have hbn : ¬ b.Nil := by rw [← Walk.length_eq_zero_iff,hb]; omega
  have hap : a.IsPath := hab.isPath_of_append_left (by simpa using hbn)
  have hbp : b.IsPath := by simpa using (hab.isPath_of_append_right han).reverse
  have hcp : c.IsPath := by simpa using (hac.isPath_of_append_right han).reverse
  have hne (p : G.Walk u z) (hp : p.IsPath) (hplen : p.length=r) : p.snd ≠ z := by
    intro he
    have hinj := hp.getVert_injOn (by change 1 ≤ p.length; omega)
      (by change p.length ≤ p.length; omega) (he.trans (by simp))
    omega
  intro hadj
  have hh : z ∈ (thetaSpanningGraph a b c).neighborSet u := hadj
  rw [thetaSpanningGraph_neighborSet_start r hr a b c ha hb hc hab hac] at hh
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hh
  rcases hh with hh | hh | hh
  · exact hne a hap ha hh.symm
  · exact hne b hbp hb hh.symm
  · exact hne c hcp hc hh.symm

#print axioms thetaSpanningGraph_nonroot_neighborSet_pair
#print axioms thetaSpanningGraph_not_adj_roots
end GillibertGeodesicDeletion
