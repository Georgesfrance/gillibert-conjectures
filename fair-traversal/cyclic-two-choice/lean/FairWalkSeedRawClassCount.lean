import AutEdgeAction

namespace GillibertFairTraversal
open SimpleGraph

theorem typed_edge_mem_image_iff {W : Type*} [DecidableEq W]
    (G : SimpleGraph W) (F : Finset G.edgeSet) (e : G.edgeSet) :
    e.val ∈ F.image Subtype.val ↔ e ∈ F := by
  constructor
  · intro he
    obtain ⟨f,hf,hval⟩ := Finset.mem_image.mp he
    have hh : f=e := Subtype.ext hval
    exact hh ▸ hf
  · intro he
    exact Finset.mem_image.mpr ⟨e,he,rfl⟩

theorem walkSeed_inter_card_raw {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] {a b : W}
    (q : G.Walk a b) (F : Finset G.edgeSet) :
    (walkSeedEdges G q ∩ F).card=
      (q.edges.toFinset.filter fun e => e ∈ F.image Subtype.val).card := by
  classical
  apply Finset.card_bij (fun e _ => e.val)
  · intro e he
    obtain ⟨hs,hF⟩ := Finset.mem_inter.mp he
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (Finset.mem_filter.mp hs).2,
      Finset.mem_image.mpr ⟨e,hF,rfl⟩⟩
  · intro e he f hf hval
    exact Subtype.ext hval
  · intro e he
    obtain ⟨he,hF⟩ := Finset.mem_filter.mp he
    obtain ⟨f,hf,hval⟩ := Finset.mem_image.mp hF
    have hq : f.val ∈ q.edges := by simpa only [hval] using List.mem_toFinset.mp he
    exact ⟨f,Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩,hf⟩,hval⟩

#print axioms walkSeed_inter_card_raw
end GillibertFairTraversal
