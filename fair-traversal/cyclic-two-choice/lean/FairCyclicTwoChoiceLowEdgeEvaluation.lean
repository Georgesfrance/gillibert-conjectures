import FairCyclicTwoChoiceLowWalk
import FairPairedBlockEdgeEvaluation

/-! SOURCE ONLY. Actual LOW edges in the three disjoint index families. -/
namespace GillibertFairTraversal.CyclicTwoChoice
open CyclicVoltage

theorem low_pair_eval (c mu : ℕ) [NeZero c] [NeZero mu]
    (alpha beta : ZMod c → ZMod mu) (choice : ZMod c → Bool) (branch : ZMod c)
    (hunits : ∀ i,IsUnit (beta i-alpha i)) (i : Fin c) (j : Fin mu) :
    consecutiveEdge (lowVertexOrder c mu alpha beta choice branch hunits)
      (pairedEdgeMap c mu (NeZero.pos c) (NeZero.pos mu) (.inl (i,j)))=
      s(leftPort (blockAt branch i.val)
          (macroPrefix alpha beta choice branch i.val+
            lowDelta alpha beta choice (blockAt branch i.val)*(j.val : ZMod mu)),
        rightPort (blockAt branch i.val)
          (macroPrefix alpha beta choice branch i.val+
            lowDelta alpha beta choice (blockAt branch i.val)*(j.val : ZMod mu)+
              otherChoice alpha beta choice (blockAt branch i.val))) := by
  rw [pairedEdge_pair_eval]
  exact congrArg₂ (fun u v : Vertex c mu => s(u,v))
    (lowVertexOrder_left c mu alpha beta choice branch hunits i j)
    (lowVertexOrder_right c mu alpha beta choice branch hunits i j)

theorem low_phase_eval (c mu : ℕ) [NeZero c] [NeZero mu]
    (alpha beta : ZMod c → ZMod mu) (choice : ZMod c → Bool) (branch : ZMod c)
    (hunits : ∀ i,IsUnit (beta i-alpha i)) (i : Fin c) (j : Fin (mu-1)) :
    consecutiveEdge (lowVertexOrder c mu alpha beta choice branch hunits)
      (pairedEdgeMap c mu (NeZero.pos c) (NeZero.pos mu) (.inr (.inl (i,j))))=
      s(leftPort (blockAt branch i.val)
          (macroPrefix alpha beta choice branch i.val+
            lowDelta alpha beta choice (blockAt branch i.val)*((j.val+1 : ℕ) : ZMod mu)),
        rightPort (blockAt branch i.val)
          (macroPrefix alpha beta choice branch i.val+
            lowDelta alpha beta choice (blockAt branch i.val)*((j.val+1 : ℕ) : ZMod mu)+
              fixedChoice alpha beta choice (blockAt branch i.val))) := by
  rw [pairedEdge_phase_eval]
  dsimp only [pairedBlockIndex]
  change s(lowVertexOrder c mu alpha beta choice branch hunits _,
    lowVertexOrder c mu alpha beta choice branch hunits _)=_
  rw [lowVertexOrder_right,lowVertexOrder_left]
  have he : macroPrefix alpha beta choice branch i.val+
      lowDelta alpha beta choice (blockAt branch i.val)*(j.val : ZMod mu)+
        otherChoice alpha beta choice (blockAt branch i.val)=
      macroPrefix alpha beta choice branch i.val+
        lowDelta alpha beta choice (blockAt branch i.val)*((j.val+1 : ℕ) : ZMod mu)+
          fixedChoice alpha beta choice (blockAt branch i.val) := by
    unfold lowDelta
    push_cast
    ring
  rw [he]
  exact Sym2.eq_swap

theorem low_bridge_eval (c mu : ℕ) [NeZero c] [NeZero mu]
    (alpha beta : ZMod c → ZMod mu) (choice : ZMod c → Bool) (branch : ZMod c)
    (hunits : ∀ i,IsUnit (beta i-alpha i)) (i : Fin (c-1)) :
    consecutiveEdge (lowVertexOrder c mu alpha beta choice branch hunits)
      (pairedEdgeMap c mu (NeZero.pos c) (NeZero.pos mu) (.inr (.inr i)))=
      s(rightPort (blockAt branch i.val)
          (macroPrefix alpha beta choice branch (i.val+1)),
        leftPort (blockAt branch (i.val+1))
          (macroPrefix alpha beta choice branch (i.val+1))) := by
  rw [pairedEdge_bridge_eval]
  dsimp only [pairedBlockIndex]
  change s(lowVertexOrder c mu alpha beta choice branch hunits _,
    lowVertexOrder c mu alpha beta choice branch hunits _)=_
  rw [lowVertexOrder_right,lowVertexOrder_left,low_last_coordinate,prefix_succ]
  simp only [Nat.cast_zero,mul_zero,add_zero]

#print axioms low_pair_eval
#print axioms low_phase_eval
#print axioms low_bridge_eval
end GillibertFairTraversal.CyclicTwoChoice
