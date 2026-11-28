import FairCyclicTwoChoiceHighEdgeEvaluation
import FairCyclicTwoChoiceRawClassMembership

/-! SOURCE ONLY, NOT CHECKED. Classify each actual HIGH index in the
proved edge partition. No numerical class profile is a hypothesis. -/
namespace GillibertFairTraversal.CyclicTwoChoice
open CyclicVoltage

theorem high_pair_class (c mu : ℕ) [NeZero c] [NeZero mu]
    (hc : 3 ≤ c) (hmu : 2 ≤ mu) (alpha beta : ZMod c → ZMod mu)
    (choice : ZMod c → Bool) (branch : ZMod c) (hunits : ∀ i, IsUnit (beta i-alpha i))
    (e : Fin mu ≃ ZMod mu) (q : Fin mu) (i : Fin c) (j : ClassIndex c) :
    consecutiveEdge (macroVertexOrder c mu alpha beta choice branch e)
      (pairedEdgeMap mu c (NeZero.pos mu) (NeZero.pos c) (.inl (q,i))) ∈
        (edgeClass c mu alpha beta j).image Subtype.val ↔ j=(blockAt branch i.val,0) := by
  rw [high_pair_eval]
  exact raw_matching_mem_edgeClass_iff c mu alpha beta hc hmu hunits
    (blockAt branch i.val) _ j

theorem high_fixed_class (c mu : ℕ) [NeZero c] [NeZero mu]
    (hc : 3 ≤ c) (hmu : 2 ≤ mu) (alpha beta : ZMod c → ZMod mu)
    (choice : ZMod c → Bool) (branch : ZMod c) (hunits : ∀ i, IsUnit (beta i-alpha i))
    (e : Fin mu ≃ ZMod mu) (q : Fin mu) (i : Fin (c-1)) (j : ClassIndex c) :
    consecutiveEdge (macroVertexOrder c mu alpha beta choice branch e)
      (pairedEdgeMap mu c (NeZero.pos mu) (NeZero.pos c) (.inr (.inl (q,i)))) ∈
        (edgeClass c mu alpha beta j).image Subtype.val ↔
      j=(blockAt branch i.val,rimClassTag (choice (blockAt branch i.val))) := by
  rw [high_fixed_eval]
  exact raw_fixed_mem_edgeClass_iff c mu alpha beta choice hc hmu hunits
    (blockAt branch i.val) _ j

theorem high_bridge_class_location (c mu : ℕ) [NeZero c] [NeZero mu]
    (hc : 3 ≤ c) (hmu : 2 ≤ mu) (alpha beta : ZMod c → ZMod mu)
    (choice : ZMod c → Bool) (branch : ZMod c) (hunits : ∀ i, IsUnit (beta i-alpha i))
    (e : Fin mu ≃ ZMod mu) (he : BaseSteps alpha beta choice branch e)
    (q : Fin (mu-1)) (j : ClassIndex c)
    (hj : consecutiveEdge (macroVertexOrder c mu alpha beta choice branch e)
      (pairedEdgeMap mu c (NeZero.pos mu) (NeZero.pos c) (.inr (.inr q))) ∈
        (edgeClass c mu alpha beta j).image Subtype.val) :
    j=(branch,1) ∨ j=(branch,2) := by
  rcases high_bridge_color_eval c mu alpha beta choice branch e he q with ha | hb
  · rw [ha] at hj
    exact Or.inl ((raw_alpha_mem_edgeClass_iff c mu alpha beta hc hmu hunits branch _ j).mp hj)
  · rw [hb] at hj
    exact Or.inr ((raw_beta_mem_edgeClass_iff c mu alpha beta hc hmu hunits branch _ j).mp hj)

theorem high_bridge_in_branch_rims (c mu : ℕ) [NeZero c] [NeZero mu]
    (hc : 3 ≤ c) (hmu : 2 ≤ mu) (alpha beta : ZMod c → ZMod mu)
    (choice : ZMod c → Bool) (branch : ZMod c) (hunits : ∀ i, IsUnit (beta i-alpha i))
    (e : Fin mu ≃ ZMod mu) (he : BaseSteps alpha beta choice branch e)
    (q : Fin (mu-1)) :
    consecutiveEdge (macroVertexOrder c mu alpha beta choice branch e)
      (pairedEdgeMap mu c (NeZero.pos mu) (NeZero.pos c) (.inr (.inr q))) ∈
        (edgeClass c mu alpha beta (branch,1)).image Subtype.val ∨
      consecutiveEdge (macroVertexOrder c mu alpha beta choice branch e)
      (pairedEdgeMap mu c (NeZero.pos mu) (NeZero.pos c) (.inr (.inr q))) ∈
        (edgeClass c mu alpha beta (branch,2)).image Subtype.val := by
  rcases high_bridge_color_eval c mu alpha beta choice branch e he q with ha | hb
  · left
    rw [ha]
    exact (raw_alpha_mem_edgeClass_iff c mu alpha beta hc hmu hunits branch _ _).mpr rfl
  · right
    rw [hb]
    exact (raw_beta_mem_edgeClass_iff c mu alpha beta hc hmu hunits branch _ _).mpr rfl

#print axioms high_pair_class
#print axioms high_fixed_class
#print axioms high_bridge_class_location
#print axioms high_bridge_in_branch_rims
end GillibertFairTraversal.CyclicTwoChoice
