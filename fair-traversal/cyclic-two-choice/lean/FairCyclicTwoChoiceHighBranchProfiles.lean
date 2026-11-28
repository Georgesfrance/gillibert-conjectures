import FairCyclicTwoChoiceHighClassMembership
import FairCyclicTwoChoiceHighBlockFibers
import FairPairedBlockEdgeColumnCounts

/-! SOURCE ONLY, NOT CHECKED. The branch-rim count comes from all actual
bridges between macros. Neither individual branch colour count is assumed. -/
namespace GillibertFairTraversal.CyclicTwoChoice
open SimpleGraph CyclicVoltage

theorem walkSeed_two_class_card_raw {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a b : V} (P : G.Walk a b)
    (F0 F1 : Finset G.edgeSet) (hd : Disjoint F0 F1) :
    (walkSeedEdges G P ∩ F0).card+(walkSeedEdges G P ∩ F1).card =
      (P.edges.toFinset.filter fun e =>
        e ∈ F0.image Subtype.val ∨ e ∈ F1.image Subtype.val).card := by
  have hdi : Disjoint (walkSeedEdges G P ∩ F0) (walkSeedEdges G P ∩ F1) :=
    hd.mono Finset.inter_subset_right Finset.inter_subset_right
  calc
    _ = ((walkSeedEdges G P ∩ F0) ∪ (walkSeedEdges G P ∩ F1)).card :=
      (Finset.card_union_of_disjoint hdi).symm
    _ = (walkSeedEdges G P ∩ (F0 ∪ F1)).card := by
      rw [Finset.inter_union_distrib_left]
    _ = _ := by
      rw [walkSeed_inter_card_raw]
      simp only [Finset.image_union,Finset.mem_union]

theorem branch_rim_classes_disjoint (c mu : ℕ) [NeZero mu]
    (hc : 3 ≤ c) (hmu : 2 ≤ mu) (alpha beta : ZMod c → ZMod mu)
    (hunits : ∀ i, IsUnit (beta i-alpha i)) (branch : ZMod c) :
    Disjoint (edgeClass c mu alpha beta (branch,1))
      (edgeClass c mu alpha beta (branch,2)) := by
  apply Finset.disjoint_left.mpr
  intro E hE0 hE1
  obtain ⟨j,_,hunique⟩ := edgeClass_exists_unique c mu alpha beta hc hmu hunits E
  have h0 := hunique (branch,1) hE0
  have h1 := hunique (branch,2) hE1
  have hh : (1 : Fin 3)=2 := congrArg Prod.snd (h0.trans h1.symm)
  exact (by decide : (1 : Fin 3)≠2) hh

theorem high_branch_rim_filter (c mu : ℕ) [NeZero c] [NeZero mu]
    (hc : 3 ≤ c) (hmu : 2 ≤ mu) (alpha beta : ZMod c → ZMod mu)
    (choice : ZMod c → Bool) (branch : ZMod c) (hunits : ∀ i, IsUnit (beta i-alpha i))
    (e : Fin mu ≃ ZMod mu) (he : BaseSteps alpha beta choice branch e) :
    (Finset.univ.filter fun z : PairedEdgeIndex mu c =>
      consecutiveEdge (macroVertexOrder c mu alpha beta choice branch e)
        (pairedEdgeMap mu c (NeZero.pos mu) (NeZero.pos c) z) ∈
          (edgeClass c mu alpha beta (branch,1)).image Subtype.val ∨
      consecutiveEdge (macroVertexOrder c mu alpha beta choice branch e)
        (pairedEdgeMap mu c (NeZero.pos mu) (NeZero.pos c) z) ∈
          (edgeClass c mu alpha beta (branch,2)).image Subtype.val)=
    Finset.univ.filter (@allBridgesPredicate mu c) := by
  ext z
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  rcases z with ⟨q,k⟩ | (⟨q,k⟩ | q)
  · simp only [high_pair_class c mu hc hmu alpha beta choice branch hunits]
    change ((_,_) = (_,_) ∨ (_,_) = (_,_)) ↔ False
    constructor
    · rintro (h | h)
      · exact (by decide : (1 : Fin 3)≠0) (congrArg Prod.snd h)
      · exact (by decide : (2 : Fin 3)≠0) (congrArg Prod.snd h)
    · exact False.elim
  · simp only [high_fixed_class c mu hc hmu alpha beta choice branch hunits]
    change ((_,_) = (_,_) ∨ (_,_) = (_,_)) ↔ False
    constructor
    · rintro (h | h)
      · exact highPrefixBlock_ne_branch c branch k (congrArg Prod.fst h).symm
      · exact highPrefixBlock_ne_branch c branch k (congrArg Prod.fst h).symm
    · exact False.elim
  · change _ ↔ True
    exact ⟨fun _ => True.intro,fun _ =>
      high_bridge_in_branch_rims c mu hc hmu alpha beta choice branch hunits e he q⟩

theorem openMacroWalk_branch_rim_sum (c mu : ℕ) [NeZero c] [NeZero mu]
    (hc : 3 ≤ c) (hmu : 2 ≤ mu) (alpha beta : ZMod c → ZMod mu)
    (choice : ZMod c → Bool) (branch : ZMod c) (hunits : ∀ i, IsUnit (beta i-alpha i))
    (e : Fin mu ≃ ZMod mu) (he : BaseSteps alpha beta choice branch e) :
    (walkSeedEdges (graph c mu alpha beta)
        (openMacroWalk c mu hc hmu alpha beta choice branch e he).2.2 ∩
      edgeClass c mu alpha beta (branch,1)).card+
    (walkSeedEdges (graph c mu alpha beta)
        (openMacroWalk c mu hc hmu alpha beta choice branch e he).2.2 ∩
      edgeClass c mu alpha beta (branch,2)).card=mu-1 := by
  rw [walkSeed_two_class_card_raw (graph c mu alpha beta)
    (openMacroWalk c mu hc hmu alpha beta choice branch e he).2.2 _ _
    (branch_rim_classes_disjoint c mu hc hmu alpha beta hunits branch)]
  unfold openMacroWalk
  rw [pairedBlock_walk_filtered_edge_count (graph c mu alpha beta) mu c
    (NeZero.pos mu) (NeZero.pos c)]
  rw [high_branch_rim_filter c mu hc hmu alpha beta choice branch hunits e he]
  exact allBridges_card mu c

#print axioms walkSeed_two_class_card_raw
#print axioms branch_rim_classes_disjoint
#print axioms high_branch_rim_filter
#print axioms openMacroWalk_branch_rim_sum
end GillibertFairTraversal.CyclicTwoChoice
