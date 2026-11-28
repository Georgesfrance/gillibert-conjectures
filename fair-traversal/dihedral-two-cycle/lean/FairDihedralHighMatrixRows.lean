import FairDihedralHighMatrix
import FairFiniteClassSeedDecomposition

/-! SOURCE ONLY: actual row sums, obtained from the five genuine classes. -/
namespace GillibertFairTraversal.DihedralTwoCycle
open SimpleGraph

theorem five_class_seed_sum (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (A B : ZMod m) (hAB : IsUnit (B-A)) (S : Finset (graph m A B).edgeSet) :
    (S∩spokes m A B).card+
      (S∩rimClass m A B false false).card+(S∩rimClass m A B false true).card+
      (S∩rimClass m A B true false).card+(S∩rimClass m A B true true).card=S.card := by
  have hh := finite_class_seed_card_sum S (edgeClass m A B)
    (edgeClass_exists m A B) (edgeClass_pairwise_disjoint m A B hm hAB)
  simp only [Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool,edgeClass] at hh
  omega

theorem actualHighWalk_other_rim_row (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (A B : ZMod m) (hAB : IsUnit (B-A)) (b c : Bool) :
    ((walkSeedEdges (graph m A B) (actualHighWalk m hm A B hAB b c).2.2) ∩
      rimClass m A B (!b) false).card+
    ((walkSeedEdges (graph m A B) (actualHighWalk m hm A B hAB b c).2.2) ∩
      rimClass m A B (!b) true).card=m-1 := by
  have htotal := hamiltonian_walkSeedEdges_card (graph m A B)
    (actualHighWalk m hm A B hAB b c).2.2
    (actualHighWalk_isHamiltonian m hm A B hAB b c)
  have hvertices : Fintype.card (Vertex m)=4*m := by
    simp [Vertex,Fintype.card_prod,DihedralGroup.card]
    omega
  rw [hvertices] at htotal
  have hsum := five_class_seed_sum m hm A B hAB
    (walkSeedEdges (graph m A B) (actualHighWalk m hm A B hAB b c).2.2)
  have hspoke := actualHighWalk_spoke_count m hm A B hAB b c
  have hselected := actualHighWalk_selected_count m hm A B hAB b c
  have hopposite := actualHighWalk_opposite_count m hm A B hAB b c
  cases b <;> cases c <;> simp only [Bool.not_false,Bool.not_true] at * <;> omega

theorem highMatrixX_rows (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (A B : ZMod m) (hAB : IsUnit (B-A)) :
    ∀ c,highMatrixX m hm A B hAB c 0+highMatrixX m hm A B hAB c 1=m-1 := by
  intro c
  simpa [highMatrixX,matrixColor] using
    actualHighWalk_other_rim_row m hm A B hAB false (matrixColor c)

theorem highMatrixY_rows (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (A B : ZMod m) (hAB : IsUnit (B-A)) :
    ∀ c,highMatrixY m hm A B hAB c 0+highMatrixY m hm A B hAB c 1=m-1 := by
  intro c
  simpa [highMatrixY,matrixColor] using
    actualHighWalk_other_rim_row m hm A B hAB true (matrixColor c)

#print axioms five_class_seed_sum
#print axioms actualHighWalk_other_rim_row
#print axioms highMatrixX_rows
#print axioms highMatrixY_rows
end GillibertFairTraversal.DihedralTwoCycle
