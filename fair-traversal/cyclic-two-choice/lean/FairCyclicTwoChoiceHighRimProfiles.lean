import FairCyclicTwoChoiceHighClassMembership
import FairCyclicTwoChoiceHighBlockFibers
import FairPairedBlockEdgeColumnCounts

/-! SOURCE ONLY, NOT CHECKED. Closed rim counts outside the branch
block, obtained from actual consecutive-edge fibers. -/
namespace GillibertFairTraversal.CyclicTwoChoice
open CyclicVoltage

theorem rimClassTag_ne_zero (b : Bool) : rimClassTag b≠0 := by
  cases b <;> decide

theorem rimClassTag_not_ne (b : Bool) : rimClassTag (!b)≠rimClassTag b := by
  cases b <;> decide

theorem high_chosen_class_filter (c mu : ℕ) [NeZero c] [NeZero mu]
    (hc : 3 ≤ c) (hmu : 2 ≤ mu) (alpha beta : ZMod c → ZMod mu)
    (choice : ZMod c → Bool) (branch : ZMod c) (hunits : ∀ i, IsUnit (beta i-alpha i))
    (e : Fin mu ≃ ZMod mu) (he : BaseSteps alpha beta choice branch e)
    (i : Fin (c-1)) :
    (Finset.univ.filter fun z : PairedEdgeIndex mu c =>
      consecutiveEdge (macroVertexOrder c mu alpha beta choice branch e)
        (pairedEdgeMap mu c (NeZero.pos mu) (NeZero.pos c) z) ∈
      (edgeClass c mu alpha beta
        (blockAt branch i.val,rimClassTag (choice (blockAt branch i.val)))).image Subtype.val)=
    Finset.univ.filter (phaseColumnPredicate (A:=mu) i) := by
  ext z
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  rcases z with ⟨q,k⟩ | (⟨q,k⟩ | q)
  · rw [high_pair_class c mu hc hmu alpha beta choice branch hunits]
    change (_,_) = (_,_) ↔ False
    constructor
    · intro hz
      exact rimClassTag_ne_zero _ (congrArg Prod.snd hz)
    · exact False.elim
  · rw [high_fixed_class c mu hc hmu alpha beta choice branch hunits]
    change (_,_) = (_,_) ↔ k=i
    constructor
    · intro hz
      exact (highPrefixBlock_injective c branch (congrArg Prod.fst hz)).symm
    · rintro rfl
      rfl
  · change _ ↔ False
    constructor
    · intro hz
      rcases high_bridge_class_location c mu hc hmu alpha beta choice branch hunits
          e he q _ hz with h | h
      · exact highPrefixBlock_ne_branch c branch i (congrArg Prod.fst h)
      · exact highPrefixBlock_ne_branch c branch i (congrArg Prod.fst h)
    · exact False.elim

theorem high_opposite_class_filter (c mu : ℕ) [NeZero c] [NeZero mu]
    (hc : 3 ≤ c) (hmu : 2 ≤ mu) (alpha beta : ZMod c → ZMod mu)
    (choice : ZMod c → Bool) (branch : ZMod c) (hunits : ∀ i, IsUnit (beta i-alpha i))
    (e : Fin mu ≃ ZMod mu) (he : BaseSteps alpha beta choice branch e)
    (i : Fin (c-1)) :
    (Finset.univ.filter fun z : PairedEdgeIndex mu c =>
      consecutiveEdge (macroVertexOrder c mu alpha beta choice branch e)
        (pairedEdgeMap mu c (NeZero.pos mu) (NeZero.pos c) z) ∈
      (edgeClass c mu alpha beta
        (blockAt branch i.val,rimClassTag (!(choice (blockAt branch i.val))))).image Subtype.val)=∅ := by
  apply Finset.filter_eq_empty_iff.mpr
  intro z _ hz
  rcases z with ⟨q,k⟩ | (⟨q,k⟩ | q)
  · have h := (high_pair_class c mu hc hmu alpha beta choice branch hunits e q k _).mp hz
    exact rimClassTag_ne_zero _ (congrArg Prod.snd h)
  · have h := (high_fixed_class c mu hc hmu alpha beta choice branch hunits e q k _).mp hz
    have hki : k=i := (highPrefixBlock_injective c branch (congrArg Prod.fst h)).symm
    subst k
    exact rimClassTag_not_ne _ (congrArg Prod.snd h)
  · rcases high_bridge_class_location c mu hc hmu alpha beta choice branch hunits
        e he q _ hz with h | h
    · exact highPrefixBlock_ne_branch c branch i (congrArg Prod.fst h)
    · exact highPrefixBlock_ne_branch c branch i (congrArg Prod.fst h)

theorem openMacroWalk_chosen_rim_count (c mu : ℕ) [NeZero c] [NeZero mu]
    (hc : 3 ≤ c) (hmu : 2 ≤ mu) (alpha beta : ZMod c → ZMod mu)
    (choice : ZMod c → Bool) (branch : ZMod c) (hunits : ∀ i, IsUnit (beta i-alpha i))
    (e : Fin mu ≃ ZMod mu) (he : BaseSteps alpha beta choice branch e)
    (i : Fin (c-1)) :
    (walkSeedEdges (graph c mu alpha beta)
        (openMacroWalk c mu hc hmu alpha beta choice branch e he).2.2 ∩
      edgeClass c mu alpha beta
        (blockAt branch i.val,rimClassTag (choice (blockAt branch i.val)))).card=mu := by
  rw [walkSeed_inter_card_raw]
  unfold openMacroWalk
  rw [pairedBlock_walk_filtered_edge_count (graph c mu alpha beta) mu c
    (NeZero.pos mu) (NeZero.pos c)]
  rw [high_chosen_class_filter c mu hc hmu alpha beta choice branch hunits e he i]
  exact phaseColumn_card mu c i

theorem openMacroWalk_opposite_rim_count (c mu : ℕ) [NeZero c] [NeZero mu]
    (hc : 3 ≤ c) (hmu : 2 ≤ mu) (alpha beta : ZMod c → ZMod mu)
    (choice : ZMod c → Bool) (branch : ZMod c) (hunits : ∀ i, IsUnit (beta i-alpha i))
    (e : Fin mu ≃ ZMod mu) (he : BaseSteps alpha beta choice branch e)
    (i : Fin (c-1)) :
    (walkSeedEdges (graph c mu alpha beta)
        (openMacroWalk c mu hc hmu alpha beta choice branch e he).2.2 ∩
      edgeClass c mu alpha beta
        (blockAt branch i.val,rimClassTag (!(choice (blockAt branch i.val))))).card=0 := by
  rw [walkSeed_inter_card_raw]
  unfold openMacroWalk
  rw [pairedBlock_walk_filtered_edge_count (graph c mu alpha beta) mu c
    (NeZero.pos mu) (NeZero.pos c)]
  rw [high_opposite_class_filter c mu hc hmu alpha beta choice branch hunits e he i,
    Finset.card_empty]

#print axioms high_chosen_class_filter
#print axioms high_opposite_class_filter
#print axioms openMacroWalk_chosen_rim_count
#print axioms openMacroWalk_opposite_rim_count
end GillibertFairTraversal.CyclicTwoChoice
