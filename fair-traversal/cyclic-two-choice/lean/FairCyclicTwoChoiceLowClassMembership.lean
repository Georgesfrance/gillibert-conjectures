import FairCyclicTwoChoiceLowEdgeEvaluation
import FairCyclicTwoChoiceRawClassMembership

/-! SOURCE ONLY. Each actual LOW index has its actual deck edge class. -/
namespace GillibertFairTraversal.CyclicTwoChoice
open CyclicVoltage

theorem low_pair_class (c mu : ℕ) [NeZero c] [NeZero mu]
    (hc : 3 ≤ c) (hmu : 2 ≤ mu) (alpha beta : ZMod c → ZMod mu)
    (choice : ZMod c → Bool) (branch : ZMod c) (hunits : ∀i,IsUnit (beta i-alpha i))
    (i : Fin c) (q : Fin mu) (j : ClassIndex c) :
    consecutiveEdge (lowVertexOrder c mu alpha beta choice branch hunits)
      (pairedEdgeMap c mu (NeZero.pos c) (NeZero.pos mu) (.inl (i,q)))∈
        (edgeClass c mu alpha beta j).image Subtype.val ↔
      j=(blockAt branch i.val,if choice (blockAt branch i.val) then 1 else 2) := by
  rw [low_pair_eval]
  cases hh : choice (blockAt branch i.val)
  · simpa [otherChoice,hh] using raw_beta_mem_edgeClass_iff c mu alpha beta hc hmu hunits
      (blockAt branch i.val) _ j
  · simpa [otherChoice,hh] using raw_alpha_mem_edgeClass_iff c mu alpha beta hc hmu hunits
      (blockAt branch i.val) _ j

theorem low_phase_class (c mu : ℕ) [NeZero c] [NeZero mu]
    (hc : 3 ≤ c) (hmu : 2 ≤ mu) (alpha beta : ZMod c → ZMod mu)
    (choice : ZMod c → Bool) (branch : ZMod c) (hunits : ∀i,IsUnit (beta i-alpha i))
    (i : Fin c) (q : Fin (mu-1)) (j : ClassIndex c) :
    consecutiveEdge (lowVertexOrder c mu alpha beta choice branch hunits)
      (pairedEdgeMap c mu (NeZero.pos c) (NeZero.pos mu) (.inr (.inl (i,q))))∈
        (edgeClass c mu alpha beta j).image Subtype.val ↔
      j=(blockAt branch i.val,if choice (blockAt branch i.val) then 2 else 1) := by
  rw [low_phase_eval]
  cases hh : choice (blockAt branch i.val)
  · simpa [fixedChoice,hh] using raw_alpha_mem_edgeClass_iff c mu alpha beta hc hmu hunits
      (blockAt branch i.val) _ j
  · simpa [fixedChoice,hh] using raw_beta_mem_edgeClass_iff c mu alpha beta hc hmu hunits
      (blockAt branch i.val) _ j

theorem low_bridge_class (c mu : ℕ) [NeZero c] [NeZero mu]
    (hc : 3 ≤ c) (hmu : 2 ≤ mu) (alpha beta : ZMod c → ZMod mu)
    (choice : ZMod c → Bool) (branch : ZMod c) (hunits : ∀i,IsUnit (beta i-alpha i))
    (i : Fin (c-1)) (j : ClassIndex c) :
    consecutiveEdge (lowVertexOrder c mu alpha beta choice branch hunits)
      (pairedEdgeMap c mu (NeZero.pos c) (NeZero.pos mu) (.inr (.inr i)))∈
        (edgeClass c mu alpha beta j).image Subtype.val ↔ j=(blockAt branch (i.val+1),0) := by
  rw [low_bridge_eval]
  have hb : blockAt branch (i.val+1)-1=blockAt branch i.val := by
    unfold blockAt
    push_cast
    abel
  simpa only [hb] using raw_matching_mem_edgeClass_iff c mu alpha beta hc hmu hunits
    (blockAt branch (i.val+1)) _ j

#print axioms low_pair_class
#print axioms low_phase_class
#print axioms low_bridge_class
end GillibertFairTraversal.CyclicTwoChoice
