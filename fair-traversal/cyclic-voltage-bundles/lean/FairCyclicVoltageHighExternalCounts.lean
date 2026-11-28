import FairCyclicVoltageHighExternalCover

namespace GillibertFairTraversal.CyclicVoltage
open SimpleGraph

/- SOURCE ONLY: cardinalities concern actual HIGH walk edges, not
abstract supplied witness vectors. -/
theorem highLift_external_seed_count
    {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (p : ℕ) [NeZero p] (hp : 3 ≤ p)
    (α : V → V → ZMod p)
    (hα : ∀ u v, H.Adj u v → α v u = -α u v)
    {u v : V} (q : H.Walk u v) (hq : q.IsHamiltonian)
    (hn : 2 ≤ q.support.length) (b : H.edgeSet) :
    (((highLift H p hp α hα q hq hn).2.2.edges.toFinset).filter
      fun e => e.map Prod.fst=b.val).card=if b.val∈q.edges then p else 0 := by
  classical
  by_cases hb : b.val∈q.edges
  · rw [if_pos hb]
    have hset : ((highLift H p hp α hα q hq hn).2.2.edges.toFinset.filter
        fun e => e.map Prod.fst=b.val)=
        (externalEdgeClass H p α hα b).image Subtype.val := by
      ext z
      simp only [Finset.mem_filter,List.mem_toFinset,Finset.mem_image]
      constructor
      · rintro ⟨hz,hproj⟩
        let e : (bundle H p α hα).edgeSet :=
          ⟨z,(highLift H p hp α hα q hq hn).2.2.edges_subset_edgeSet hz⟩
        exact ⟨e,(mem_baseEdgeClass H p α hα _ e).mpr hproj,rfl⟩
      · rintro ⟨e,he,rfl⟩
        exact ⟨highLift_contains_external_class_of_selected_base_edge H p hp α hα
          q hq hn b hb e he,(mem_baseEdgeClass H p α hα _ e).mp he⟩
    rw [hset,Finset.card_image_of_injective _ Subtype.val_injective]
    let x := b.val.out.1
    let y := b.val.out.2
    have hrepr : s(x,y)=b.val := b.val.out_eq
    have hxy : H.Adj x y := H.mem_edgeSet.mp (by rw [hrepr]; exact b.property)
    have hb' : (⟨s(x,y),hxy⟩ : H.edgeSet)=b := Subtype.ext hrepr
    rw [← hb']
    exact externalEdgeClass_card H p α hα x y hxy
  · rw [if_neg hb]
    have hset : ((highLift H p hp α hα q hq hn).2.2.edges.toFinset.filter
        fun e => e.map Prod.fst=b.val)=∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro e he hproj
      apply hb
      exact highLift_external_edge_projects_to_base_path H p hp α hα q hq hn b e
        (List.mem_toFinset.mp he) hproj
    rw [hset,Finset.card_empty]

#print axioms highLift_external_seed_count
end GillibertFairTraversal.CyclicVoltage
