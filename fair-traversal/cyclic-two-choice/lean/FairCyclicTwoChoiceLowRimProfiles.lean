import FairCyclicTwoChoiceLowClassMembership
import FairPairedBlockEdgeFiberCounts
import FairCyclicTwoChoiceLowBlockFibers

/-! SOURCE ONLY. Closed actual rim profiles of the constructed LOW. -/
namespace GillibertFairTraversal.CyclicTwoChoice
open CyclicVoltage

theorem low_other_class_filter (c mu : ℕ) [NeZero c] [NeZero mu]
    (hc : 3 ≤ c) (hmu : 2 ≤ mu) (alpha beta : ZMod c → ZMod mu)
    (choice : ZMod c → Bool) (branch : ZMod c) (hunits : ∀i,IsUnit (beta i-alpha i))
    (i : Fin c) :
    (Finset.univ.filter fun z : PairedEdgeIndex c mu =>
      consecutiveEdge (lowVertexOrder c mu alpha beta choice branch hunits)
        (pairedEdgeMap c mu (NeZero.pos c) (NeZero.pos mu) z)∈
      (edgeClass c mu alpha beta
        (blockAt branch i.val,if choice (blockAt branch i.val) then 1 else 2)).image Subtype.val)=
    Finset.univ.filter (pairFiberPredicate (B:=mu) i) := by
  ext z
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  rcases z with ⟨i',q⟩ | (⟨i',q⟩ | k)
  · rw [low_pair_class c mu hc hmu alpha beta choice branch hunits]
    change (_,_) = (_,_) ↔ i'=i
    constructor
    · intro he
      exact (lowBlockAt_injective c branch (congrArg Prod.fst he)).symm
    · rintro rfl
      rfl
  · rw [low_phase_class c mu hc hmu alpha beta choice branch hunits]
    change (_,_) = (_,_) ↔ False
    constructor
    · intro he
      have hii := lowBlockAt_injective c branch (congrArg Prod.fst he)
      subst i'
      have hh := congrArg (fun z : ClassIndex c => z.2.val) he
      cases hchoice : choice (blockAt branch i.val) <;> simp [hchoice] at hh
    · exact False.elim
  · rw [low_bridge_class c mu hc hmu alpha beta choice branch hunits]
    change (_,_) = (_,_) ↔ False
    constructor
    · intro he
      have hh := congrArg (fun z : ClassIndex c => z.2.val) he
      cases hchoice : choice (blockAt branch i.val) <;> simp [hchoice] at hh
    · exact False.elim

theorem low_omitted_class_filter (c mu : ℕ) [NeZero c] [NeZero mu]
    (hc : 3 ≤ c) (hmu : 2 ≤ mu) (alpha beta : ZMod c → ZMod mu)
    (choice : ZMod c → Bool) (branch : ZMod c) (hunits : ∀i,IsUnit (beta i-alpha i))
    (i : Fin c) :
    (Finset.univ.filter fun z : PairedEdgeIndex c mu =>
      consecutiveEdge (lowVertexOrder c mu alpha beta choice branch hunits)
        (pairedEdgeMap c mu (NeZero.pos c) (NeZero.pos mu) z)∈
      (edgeClass c mu alpha beta
        (blockAt branch i.val,if choice (blockAt branch i.val) then 2 else 1)).image Subtype.val)=
    Finset.univ.filter (phaseFiberPredicate (B:=mu) i) := by
  ext z
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  rcases z with ⟨i',q⟩ | (⟨i',q⟩ | k)
  · rw [low_pair_class c mu hc hmu alpha beta choice branch hunits]
    change (_,_) = (_,_) ↔ False
    constructor
    · intro he
      have hii := lowBlockAt_injective c branch (congrArg Prod.fst he)
      subst i'
      have hh := congrArg (fun z : ClassIndex c => z.2.val) he
      cases hchoice : choice (blockAt branch i.val) <;> simp [hchoice] at hh
    · exact False.elim
  · rw [low_phase_class c mu hc hmu alpha beta choice branch hunits]
    change (_,_) = (_,_) ↔ i'=i
    constructor
    · intro he
      exact (lowBlockAt_injective c branch (congrArg Prod.fst he)).symm
    · rintro rfl
      rfl
  · rw [low_bridge_class c mu hc hmu alpha beta choice branch hunits]
    change (_,_) = (_,_) ↔ False
    constructor
    · intro he
      have hh := congrArg (fun z : ClassIndex c => z.2.val) he
      cases hchoice : choice (blockAt branch i.val) <;> simp [hchoice] at hh
    · exact False.elim

theorem lowWalk_other_class_seed_count (c mu : ℕ) [NeZero c] [NeZero mu]
    (hc : 3 ≤ c) (hmu : 2 ≤ mu) (alpha beta : ZMod c → ZMod mu)
    (choice : ZMod c → Bool) (branch : ZMod c) (hunits : ∀i,IsUnit (beta i-alpha i))
    (i : Fin c) :
    (walkSeedEdges (graph c mu alpha beta) (lowWalk c mu hc hmu alpha beta choice branch hunits).2.2 ∩
      edgeClass c mu alpha beta
        (blockAt branch i.val,if choice (blockAt branch i.val) then 1 else 2)).card=mu := by
  rw [walkSeed_inter_card_raw]
  unfold lowWalk
  rw [pairedBlock_walk_filtered_edge_count (graph c mu alpha beta) c mu (NeZero.pos c) (NeZero.pos mu)]
  rw [low_other_class_filter c mu hc hmu alpha beta choice branch hunits]
  exact pairFiber_card c mu i

theorem lowWalk_omitted_class_seed_count (c mu : ℕ) [NeZero c] [NeZero mu]
    (hc : 3 ≤ c) (hmu : 2 ≤ mu) (alpha beta : ZMod c → ZMod mu)
    (choice : ZMod c → Bool) (branch : ZMod c) (hunits : ∀i,IsUnit (beta i-alpha i))
    (i : Fin c) :
    (walkSeedEdges (graph c mu alpha beta) (lowWalk c mu hc hmu alpha beta choice branch hunits).2.2 ∩
      edgeClass c mu alpha beta
        (blockAt branch i.val,if choice (blockAt branch i.val) then 2 else 1)).card=mu-1 := by
  rw [walkSeed_inter_card_raw]
  unfold lowWalk
  rw [pairedBlock_walk_filtered_edge_count (graph c mu alpha beta) c mu (NeZero.pos c) (NeZero.pos mu)]
  rw [low_omitted_class_filter c mu hc hmu alpha beta choice branch hunits]
  exact phaseFiber_card c mu i

#print axioms low_other_class_filter
#print axioms low_omitted_class_filter
#print axioms lowWalk_other_class_seed_count
#print axioms lowWalk_omitted_class_seed_count
end GillibertFairTraversal.CyclicTwoChoice
