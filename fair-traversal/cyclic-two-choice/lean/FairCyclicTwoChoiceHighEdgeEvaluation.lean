import FairCyclicTwoChoiceOpenMacro
import FairPairedBlockEdgeEvaluation

/-! SOURCE ONLY, NOT CHECKED. Actual HIGH edges in the common paired
index partition, with A=mu and B=c. Numeric profiles are not premises. -/
namespace GillibertFairTraversal.CyclicTwoChoice
open CyclicVoltage

theorem high_pair_eval (c mu : ℕ) [NeZero c] [NeZero mu]
    (alpha beta : ZMod c → ZMod mu) (choice : ZMod c → Bool) (branch : ZMod c)
    (e : Fin mu ≃ ZMod mu) (q : Fin mu) (i : Fin c) :
    consecutiveEdge (macroVertexOrder c mu alpha beta choice branch e)
      (pairedEdgeMap mu c (NeZero.pos mu) (NeZero.pos c) (.inl (q,i))) =
      s(rightPort (blockAt branch i.val-1)
          (e q+macroPrefix alpha beta choice branch i.val),
        leftPort (blockAt branch i.val)
          (e q+macroPrefix alpha beta choice branch i.val)) := by
  rw [pairedEdge_pair_eval]
  dsimp only [pairedBlockIndex]
  rw [macroVertexOrder_even,macroVertexOrder_odd]
  have hi : blockAt branch i.val-1=branch+(i.val : ZMod c) := by
    unfold blockAt
    abel
  rw [hi]

theorem high_fixed_eval (c mu : ℕ) [NeZero c] [NeZero mu]
    (alpha beta : ZMod c → ZMod mu) (choice : ZMod c → Bool) (branch : ZMod c)
    (e : Fin mu ≃ ZMod mu) (q : Fin mu) (i : Fin (c-1)) :
    consecutiveEdge (macroVertexOrder c mu alpha beta choice branch e)
      (pairedEdgeMap mu c (NeZero.pos mu) (NeZero.pos c) (.inr (.inl (q,i)))) =
      s(leftPort (blockAt branch i.val)
          (e q+macroPrefix alpha beta choice branch i.val),
        rightPort (blockAt branch i.val)
          (e q+macroPrefix alpha beta choice branch i.val+
            fixedChoice alpha beta choice (blockAt branch i.val))) := by
  rw [pairedEdge_phase_eval]
  dsimp only [pairedBlockIndex]
  rw [macroVertexOrder_odd,macroVertexOrder_even,prefix_succ]
  have hb : branch+((i.val+1 : ℕ) : ZMod c)=blockAt branch i.val := by
    unfold blockAt
    push_cast
    abel
  rw [hb]
  simp only [add_assoc]

theorem high_bridge_eval (c mu : ℕ) [NeZero c] [NeZero mu]
    (alpha beta : ZMod c → ZMod mu) (choice : ZMod c → Bool) (branch : ZMod c)
    (e : Fin mu ≃ ZMod mu) (q : Fin (mu-1)) :
    consecutiveEdge (macroVertexOrder c mu alpha beta choice branch e)
      (pairedEdgeMap mu c (NeZero.pos mu) (NeZero.pos c) (.inr (.inr q))) =
      s(leftPort branch
          (e ⟨q.val,by have := q.isLt; omega⟩+
            macroPrefix alpha beta choice branch (c-1)),
        rightPort branch (e ⟨q.val+1,by have := q.isLt; omega⟩)) := by
  rw [pairedEdge_bridge_eval]
  dsimp only [pairedBlockIndex]
  rw [macroVertexOrder_odd,macroVertexOrder_even,blockAt_last,prefix_zero]
  simp only [Nat.cast_zero,add_zero]

theorem high_bridge_color_eval (c mu : ℕ) [NeZero c] [NeZero mu]
    (alpha beta : ZMod c → ZMod mu) (choice : ZMod c → Bool) (branch : ZMod c)
    (e : Fin mu ≃ ZMod mu) (he : BaseSteps alpha beta choice branch e)
    (q : Fin (mu-1)) :
    let x := e ⟨q.val,by have := q.isLt; omega⟩+
      macroPrefix alpha beta choice branch (c-1)
    consecutiveEdge (macroVertexOrder c mu alpha beta choice branch e)
        (pairedEdgeMap mu c (NeZero.pos mu) (NeZero.pos c) (.inr (.inr q))) =
        s(leftPort branch x,rightPort branch (x+alpha branch)) ∨
      consecutiveEdge (macroVertexOrder c mu alpha beta choice branch e)
        (pairedEdgeMap mu c (NeZero.pos mu) (NeZero.pos c) (.inr (.inr q))) =
        s(leftPort branch x,rightPort branch (x+beta branch)) := by
  dsimp only
  simp only [high_bridge_eval]
  rcases he q.val (by have := q.isLt; omega) with ha | hb
  · left
    rw [ha]
    simp only [jumpA,add_assoc]
  · right
    rw [hb]
    simp only [jumpB,add_assoc]

#print axioms high_pair_eval
#print axioms high_fixed_eval
#print axioms high_bridge_eval
#print axioms high_bridge_color_eval
end GillibertFairTraversal.CyclicTwoChoice
