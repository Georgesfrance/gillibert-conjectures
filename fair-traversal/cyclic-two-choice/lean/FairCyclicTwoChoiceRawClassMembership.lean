import FairCyclicTwoChoiceEdgeClasses
import FairWalkSeedRawClassCount

/-! SOURCE ONLY, NOT CHECKED. Raw Sym2 edge membership in the actual
typed classes. Shared by HIGH and LOW counting; no profile is assumed. -/
namespace GillibertFairTraversal.CyclicTwoChoice

def rimClassTag (b : Bool) : Fin 3 := if b then 2 else 1

theorem raw_matching_mem_edgeClass_iff (c mu : ℕ) [NeZero mu]
    (alpha beta : ZMod c → ZMod mu) (hc : 3 ≤ c) (hmu : 2 ≤ mu)
    (hunits : ∀ i, IsUnit (beta i-alpha i))
    (i : ZMod c) (x : ZMod mu) (j : ClassIndex c) :
    s(rightPort (i-1) x,leftPort i x) ∈
        (edgeClass c mu alpha beta j).image Subtype.val ↔ j=(i,0) := by
  change (matchingEdge c mu alpha beta i x).val ∈
    (edgeClass c mu alpha beta j).image Subtype.val ↔ _
  rw [typed_edge_mem_image_iff]
  exact matchingEdge_mem_edgeClass_iff c mu alpha beta hc hmu hunits i x j

theorem raw_alpha_mem_edgeClass_iff (c mu : ℕ) [NeZero mu]
    (alpha beta : ZMod c → ZMod mu) (hc : 3 ≤ c) (hmu : 2 ≤ mu)
    (hunits : ∀ i, IsUnit (beta i-alpha i))
    (i : ZMod c) (x : ZMod mu) (j : ClassIndex c) :
    s(leftPort i x,rightPort i (x+alpha i)) ∈
        (edgeClass c mu alpha beta j).image Subtype.val ↔ j=(i,1) := by
  change (alphaEdge c mu alpha beta i x).val ∈
    (edgeClass c mu alpha beta j).image Subtype.val ↔ _
  rw [typed_edge_mem_image_iff]
  exact alphaEdge_mem_edgeClass_iff c mu alpha beta hc hmu hunits i x j

theorem raw_beta_mem_edgeClass_iff (c mu : ℕ) [NeZero mu]
    (alpha beta : ZMod c → ZMod mu) (hc : 3 ≤ c) (hmu : 2 ≤ mu)
    (hunits : ∀ i, IsUnit (beta i-alpha i))
    (i : ZMod c) (x : ZMod mu) (j : ClassIndex c) :
    s(leftPort i x,rightPort i (x+beta i)) ∈
        (edgeClass c mu alpha beta j).image Subtype.val ↔ j=(i,2) := by
  change (betaEdge c mu alpha beta i x).val ∈
    (edgeClass c mu alpha beta j).image Subtype.val ↔ _
  rw [typed_edge_mem_image_iff]
  exact betaEdge_mem_edgeClass_iff c mu alpha beta hc hmu hunits i x j

theorem raw_fixed_mem_edgeClass_iff (c mu : ℕ) [NeZero mu]
    (alpha beta : ZMod c → ZMod mu) (choice : ZMod c → Bool)
    (hc : 3 ≤ c) (hmu : 2 ≤ mu) (hunits : ∀ i, IsUnit (beta i-alpha i))
    (i : ZMod c) (x : ZMod mu) (j : ClassIndex c) :
    s(leftPort i x,rightPort i (x+fixedChoice alpha beta choice i)) ∈
        (edgeClass c mu alpha beta j).image Subtype.val ↔ j=(i,rimClassTag (choice i)) := by
  cases hi : choice i
  · simpa only [fixedChoice,hi,Bool.false_eq_true,if_false,rimClassTag] using
      raw_alpha_mem_edgeClass_iff c mu alpha beta hc hmu hunits i x j
  · simpa only [fixedChoice,hi,if_true,rimClassTag] using
      raw_beta_mem_edgeClass_iff c mu alpha beta hc hmu hunits i x j

#print axioms raw_matching_mem_edgeClass_iff
#print axioms raw_alpha_mem_edgeClass_iff
#print axioms raw_beta_mem_edgeClass_iff
#print axioms raw_fixed_mem_edgeClass_iff
end GillibertFairTraversal.CyclicTwoChoice
