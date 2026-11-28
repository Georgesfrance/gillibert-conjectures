import FairDihedralTwoCycleHighProfiles
import FairTwoByTwoNaturalMix

/-! SOURCE ONLY: the mixing matrix is extracted from actual Hamiltonian walks.
Its row-sum proof still needs the finite five-class cardinal decomposition.
No Fair conclusion with postulated path profiles is introduced here. -/
namespace GillibertFairTraversal.DihedralTwoCycle
open SimpleGraph

noncomputable def actualHighOrder (m : ℕ) (hm : 2 ≤ m) (A B : ZMod m)
    (hAB : IsUnit (B-A)) (b c : Bool) : Fin m ≃ ZMod m :=
  Classical.choose (exists_high_base_order m hm A B hAB b c)

theorem actualHighOrder_steps (m : ℕ) (hm : 2 ≤ m) (A B : ZMod m)
    (hAB : IsUnit (B-A)) (b c : Bool) :
    HighSteps m A B b c (actualHighOrder m hm A B hAB b c) :=
  Classical.choose_spec (exists_high_base_order m hm A B hAB b c)

noncomputable def actualHighWalk (m : ℕ) (hm : 2 ≤ m) (A B : ZMod m)
    (hAB : IsUnit (B-A)) (b c : Bool) :
    Σ x : Vertex m, Σ y : Vertex m, (graph m A B).Walk x y :=
  highLift m hm A B b c (actualHighOrder m hm A B hAB b c)
    (actualHighOrder_steps m hm A B hAB b c)

theorem actualHighWalk_isHamiltonian (m : ℕ) (hm : 2 ≤ m) (A B : ZMod m)
    (hAB : IsUnit (B-A)) (b c : Bool) :
    (actualHighWalk m hm A B hAB b c).2.2.IsHamiltonian :=
  highLift_isHamiltonian m hm A B b c _ _

def matrixColor (i : Fin 2) : Bool := decide (i=1)

noncomputable def highMatrixX (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (A B : ZMod m) (hAB : IsUnit (B-A)) : Fin 2 → Fin 2 → ℕ := fun c d =>
  ((walkSeedEdges (graph m A B)
    (actualHighWalk m hm A B hAB false (matrixColor c)).2.2) ∩
      rimClass m A B true (matrixColor d)).card

noncomputable def highMatrixY (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (A B : ZMod m) (hAB : IsUnit (B-A)) : Fin 2 → Fin 2 → ℕ := fun c d =>
  ((walkSeedEdges (graph m A B)
    (actualHighWalk m hm A B hAB true (matrixColor c)).2.2) ∩
      rimClass m A B false (matrixColor d)).card

theorem actualHighWalk_spoke_count (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (A B : ZMod m) (hAB : IsUnit (B-A)) (b c : Bool) :
    ((walkSeedEdges (graph m A B) (actualHighWalk m hm A B hAB b c).2.2) ∩
      spokes m A B).card=2*m :=
  highLift_spoke_count m hm A B b c _ _

theorem actualHighWalk_selected_count (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (A B : ZMod m) (hAB : IsUnit (B-A)) (b c : Bool) :
    ((walkSeedEdges (graph m A B) (actualHighWalk m hm A B hAB b c).2.2) ∩
      rimClass m A B b c).card=m :=
  highLift_selected_rim_count m hm A B b c _ _

theorem actualHighWalk_opposite_count (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (A B : ZMod m) (hAB : IsUnit (B-A)) (b c : Bool) :
    ((walkSeedEdges (graph m A B) (actualHighWalk m hm A B hAB b c).2.2) ∩
      rimClass m A B b (!c)).card=0 :=
  highLift_opposite_rim_count m hm A B hAB b c _ _

#print axioms actualHighWalk_isHamiltonian
#print axioms actualHighWalk_spoke_count
#print axioms actualHighWalk_selected_count
#print axioms actualHighWalk_opposite_count
end GillibertFairTraversal.DihedralTwoCycle
