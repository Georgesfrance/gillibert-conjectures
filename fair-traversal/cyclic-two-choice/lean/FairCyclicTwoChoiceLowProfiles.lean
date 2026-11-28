import FairCyclicTwoChoiceLowMatchingProfiles

/-! SOURCE ONLY. Actual LOW witnesses with all closed deck-class profiles.
The Hamiltonian path and every count are constructed, never assumed. -/
namespace GillibertFairTraversal.CyclicTwoChoice

theorem lowWalk_alpha_class_seed_count (c mu : ℕ) [NeZero c] [NeZero mu]
    (hc : 3 ≤ c) (hmu : 2 ≤ mu) (alpha beta : ZMod c → ZMod mu)
    (choice : ZMod c → Bool) (branch : ZMod c) (hunits : ∀i,IsUnit (beta i-alpha i))
    (v : ZMod c) :
    (walkSeedEdges (graph c mu alpha beta) (lowWalk c mu hc hmu alpha beta choice branch hunits).2.2 ∩
      edgeClass c mu alpha beta (v,1)).card=if choice v then mu else mu-1 := by
  let i := (lowBlockEquiv c branch).symm v
  have hi : blockAt branch i.val=v := by
    simpa only [lowBlockEquiv_apply] using (lowBlockEquiv c branch).apply_symm_apply v
  cases hh : choice v
  · simpa only [hi,hh,Bool.false_eq_true,ite_false] using
      lowWalk_omitted_class_seed_count c mu hc hmu alpha beta choice branch hunits i
  · simpa only [hi,hh,ite_true] using
      lowWalk_other_class_seed_count c mu hc hmu alpha beta choice branch hunits i

theorem lowWalk_beta_class_seed_count (c mu : ℕ) [NeZero c] [NeZero mu]
    (hc : 3 ≤ c) (hmu : 2 ≤ mu) (alpha beta : ZMod c → ZMod mu)
    (choice : ZMod c → Bool) (branch : ZMod c) (hunits : ∀i,IsUnit (beta i-alpha i))
    (v : ZMod c) :
    (walkSeedEdges (graph c mu alpha beta) (lowWalk c mu hc hmu alpha beta choice branch hunits).2.2 ∩
      edgeClass c mu alpha beta (v,2)).card=if choice v then mu-1 else mu := by
  let i := (lowBlockEquiv c branch).symm v
  have hi : blockAt branch i.val=v := by
    simpa only [lowBlockEquiv_apply] using (lowBlockEquiv c branch).apply_symm_apply v
  cases hh : choice v
  · simpa only [hi,hh,Bool.false_eq_true,ite_false] using
      lowWalk_other_class_seed_count c mu hc hmu alpha beta choice branch hunits i
  · simpa only [hi,hh,ite_true] using
      lowWalk_omitted_class_seed_count c mu hc hmu alpha beta choice branch hunits i

theorem exists_actual_low_with_profiles (c mu : ℕ) [NeZero c] [NeZero mu]
    (hc : 3 ≤ c) (hmu : 2 ≤ mu) (alpha beta : ZMod c → ZMod mu)
    (choice : ZMod c → Bool) (branch : ZMod c) (hunits : ∀i,IsUnit (beta i-alpha i)) :
    ∃ (a b : Vertex c mu),∃ P : (graph c mu alpha beta).Walk a b,
      P.IsHamiltonian ∧
      (∀v,(walkSeedEdges (graph c mu alpha beta) P ∩ edgeClass c mu alpha beta (v,0)).card=
        if v=branch+1 then 0 else 1) ∧
      (∀v,(walkSeedEdges (graph c mu alpha beta) P ∩ edgeClass c mu alpha beta (v,1)).card=
        if choice v then mu else mu-1) ∧
      (∀v,(walkSeedEdges (graph c mu alpha beta) P ∩ edgeClass c mu alpha beta (v,2)).card=
        if choice v then mu-1 else mu) := by
  refine ⟨_,_,(lowWalk c mu hc hmu alpha beta choice branch hunits).2.2,
    lowWalk_isHamiltonian c mu hc hmu alpha beta choice branch hunits,?_,?_,?_⟩
  · exact lowWalk_matching_class_seed_count c mu hc hmu alpha beta choice branch hunits
  · exact lowWalk_alpha_class_seed_count c mu hc hmu alpha beta choice branch hunits
  · exact lowWalk_beta_class_seed_count c mu hc hmu alpha beta choice branch hunits

#print axioms lowWalk_alpha_class_seed_count
#print axioms lowWalk_beta_class_seed_count
#print axioms exists_actual_low_with_profiles
end GillibertFairTraversal.CyclicTwoChoice
