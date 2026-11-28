import FairCyclicTwoChoiceHighMatchingProfiles
import FairCyclicTwoChoiceHighRimProfiles
import FairCyclicTwoChoiceHighBranchProfiles

/-! SOURCE ONLY, NOT CHECKED. Construct the actual HIGH and derive ALL
matching, nonbranch-rim and branch-rim profiles inside the theorem.
No path, vertex enumeration, partition or desired profile is a premise. -/
namespace GillibertFairTraversal.CyclicTwoChoice
open SimpleGraph

theorem exists_actual_high_with_profiles (c mu : ℕ) (hc : 3 ≤ c) (hmu : 2 ≤ mu)
    (alpha beta : ZMod c → ZMod mu) (choice : ZMod c → Bool) (branch : ZMod c)
    (hunits : ∀ i, IsUnit (beta i-alpha i)) :
    letI : NeZero c := ⟨by omega⟩
    letI : NeZero mu := ⟨by omega⟩
    ∃ (a b : Vertex c mu), ∃ P : (graph c mu alpha beta).Walk a b,
      P.IsHamiltonian ∧
      (∀ v : ZMod c,
        (walkSeedEdges (graph c mu alpha beta) P ∩ edgeClass c mu alpha beta (v,0)).card=mu) ∧
      (∀ v : ZMod c, v≠branch →
        (walkSeedEdges (graph c mu alpha beta) P ∩
          edgeClass c mu alpha beta (v,rimClassTag (choice v))).card=mu ∧
        (walkSeedEdges (graph c mu alpha beta) P ∩
          edgeClass c mu alpha beta (v,rimClassTag (!(choice v)))).card=0) ∧
      ((walkSeedEdges (graph c mu alpha beta) P ∩ edgeClass c mu alpha beta (branch,1)).card+
        (walkSeedEdges (graph c mu alpha beta) P ∩ edgeClass c mu alpha beta (branch,2)).card=mu-1) := by
  letI : NeZero c := ⟨by omega⟩
  letI : NeZero mu := ⟨by omega⟩
  obtain ⟨e,he⟩ := exists_macro_base_order c mu hmu alpha beta choice branch (hunits branch)
  refine ⟨_,_,(openMacroWalk c mu hc hmu alpha beta choice branch e he).2.2,
    openMacroWalk_isHamiltonian c mu hc hmu alpha beta choice branch e he,?_,?_,?_⟩
  · intro v
    exact openMacroWalk_matching_class_count c mu hc hmu alpha beta choice branch e he v
  · intro v hv
    obtain ⟨i,hi,_⟩ := exists_unique_high_prefix_index c branch v hv
    constructor
    · simpa only [hi] using
        openMacroWalk_chosen_rim_count c mu hc hmu alpha beta choice branch hunits e he i
    · simpa only [hi] using
        openMacroWalk_opposite_rim_count c mu hc hmu alpha beta choice branch hunits e he i
  · exact openMacroWalk_branch_rim_sum c mu hc hmu alpha beta choice branch hunits e he

#print axioms exists_actual_high_with_profiles
end GillibertFairTraversal.CyclicTwoChoice
