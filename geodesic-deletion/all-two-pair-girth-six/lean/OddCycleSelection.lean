import NeighbourOrbitSelection

namespace GillibertGeodesicDeletion
open SimpleGraph

theorem even_card_of_fixedpointfree_involution
    {V : Type*} [Fintype V] [DecidableEq V]
    (f : V → V) (hf : Function.Involutive f) (hne : ∀ x, f x ≠ x) :
    Even (Fintype.card V) := by
  classical
  let K : SimpleGraph V :=
    { Adj := fun x y => f x = y
      symm := ⟨by intro x y h; subst y; exact hf x⟩
      loopless := ⟨hne⟩ }
  have hdeg (x : V) : K.degree x = 1 := by
    have hh : K.neighborFinset x = {f x} := by
      ext y
      simp [K,eq_comm]
    rw [← SimpleGraph.card_neighborFinset_eq_degree,hh]
    simp
  have hsum := K.sum_degrees_eq_twice_card_edges
  refine ⟨K.edgeFinset.card,?_⟩
  simpa [hdeg,two_mul] using hsum

/-- An involutive neighbour selection cannot cover an odd cycle in a
two-regular graph. The cycle is not assumed to be Hamiltonian in F. -/
theorem no_involutive_neighbour_selection_on_odd_cycle
    {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj]
    (hdeg : ∀ x, F.degree x = 2)
    (f : V → V) (hf : ∀ x, F.Adj x (f x)) (hinv : Function.Involutive f)
    {u : V} (c : F.Walk u u) (hc : c.IsCycle) (hodd : Odd c.length) : False := by
  classical
  have hcycles : F.IsCycles := by
    intro x hx
    rw [← F.coe_neighborFinset x, Set.ncard_coe_finset]
    exact (F.card_neighborFinset_eq_degree x).trans (hdeg x)
  let S := c.support.toFinset
  have hclosed (x : V) (hx : x ∈ S) : f x ∈ S := by
    have hx' : x ∈ c.toSubgraph.verts := c.mem_verts_toSubgraph.mpr (by simpa [S] using hx)
    have ha : c.toSubgraph.Adj x (f x) :=
      (hc.adj_toSubgraph_iff_of_isCycles hcycles hx' (f x)).mpr (hf x)
    have hm := c.mem_verts_toSubgraph.mp (c.toSubgraph.edge_vert ha.symm)
    simpa [S] using hm
  let fS : S → S := fun x => ⟨f x.val,hclosed x.val x.property⟩
  have hiS : Function.Involutive fS := by
    intro x
    apply Subtype.ext
    exact hinv x.val
  have hnS : ∀ x : S, fS x ≠ x := by
    intro x he
    exact (hf x.val).ne (congrArg Subtype.val he).symm
  have heven := even_card_of_fixedpointfree_involution fS hiS hnS
  have heq : c.support.toFinset = c.support.tail.toFinset := by
    rw [← c.cons_tail_support,List.toFinset_cons]
    exact Finset.insert_eq_of_mem (List.mem_toFinset.mpr (c.end_mem_tail_support hc.not_nil))
  have hcard : S.card = c.length := by
    change c.support.toFinset.card = c.length
    rw [heq,List.toFinset_card_of_nodup hc.support_nodup]
    simp
  have heven' : Even c.length := by simpa only [Fintype.card_coe,hcard] using heven
  obtain ⟨a,ha⟩ := heven'
  obtain ⟨b,hb⟩ := hodd
  omega

#print axioms no_involutive_neighbour_selection_on_odd_cycle
end GillibertGeodesicDeletion
