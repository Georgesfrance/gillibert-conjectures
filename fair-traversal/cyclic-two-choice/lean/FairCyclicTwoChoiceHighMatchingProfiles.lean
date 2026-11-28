import FairCyclicTwoChoiceOpenMacro
import FairCyclicTwoChoiceEdgeClasses

/-! SOURCE ONLY, NOT CHECKED. Closed matching-class counts of the
actual HIGH walk follow from its proved edge inclusion and the actual
class cardinalities. The requested counts are not supplied as premises. -/
namespace GillibertFairTraversal.CyclicTwoChoice
open SimpleGraph

theorem openMacroWalk_matching_class_count (c mu : ℕ) [NeZero c] [NeZero mu]
    (hc : 3 ≤ c) (hmu : 2 ≤ mu) (alpha beta : ZMod c → ZMod mu)
    (choice : ZMod c → Bool) (branch : ZMod c)
    (e : Fin mu ≃ ZMod mu) (he : BaseSteps alpha beta choice branch e)
    (j : ZMod c) :
    (walkSeedEdges (graph c mu alpha beta)
        (openMacroWalk c mu hc hmu alpha beta choice branch e he).2.2 ∩
      edgeClass c mu alpha beta (j,0)).card=mu := by
  have hsub : edgeClass c mu alpha beta (j,0) ⊆
      walkSeedEdges (graph c mu alpha beta)
        (openMacroWalk c mu hc hmu alpha beta choice branch e he).2.2 := by
    intro E hE
    obtain ⟨x,rfl⟩ := (mem_edgeClass_iff c mu alpha beta (j,0) E).mp hE
    rw [indexedEdge_zero]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      openMacroWalk_contains_matching c mu hc hmu alpha beta choice branch e he j x⟩
  rw [Finset.inter_eq_right.mpr hsub,edgeClass_card]

theorem exists_actual_high_with_matching_counts (c mu : ℕ) (hc : 3 ≤ c) (hmu : 2 ≤ mu)
    (alpha beta : ZMod c → ZMod mu) (choice : ZMod c → Bool) (branch : ZMod c)
    (hunit : IsUnit (beta branch-alpha branch)) :
    letI : NeZero c := ⟨by omega⟩
    letI : NeZero mu := ⟨by omega⟩
    ∃ (a b : Vertex c mu), ∃ P : (graph c mu alpha beta).Walk a b,
      P.IsHamiltonian ∧ ∀ j : ZMod c,
        (walkSeedEdges (graph c mu alpha beta) P ∩ edgeClass c mu alpha beta (j,0)).card=mu := by
  letI : NeZero c := ⟨by omega⟩
  letI : NeZero mu := ⟨by omega⟩
  obtain ⟨e,he⟩ := exists_macro_base_order c mu hmu alpha beta choice branch hunit
  refine ⟨_,_,(openMacroWalk c mu hc hmu alpha beta choice branch e he).2.2,
    openMacroWalk_isHamiltonian c mu hc hmu alpha beta choice branch e he,?_⟩
  intro j
  exact openMacroWalk_matching_class_count c mu hc hmu alpha beta choice branch e he j

#print axioms openMacroWalk_matching_class_count
#print axioms exists_actual_high_with_matching_counts
end GillibertFairTraversal.CyclicTwoChoice
