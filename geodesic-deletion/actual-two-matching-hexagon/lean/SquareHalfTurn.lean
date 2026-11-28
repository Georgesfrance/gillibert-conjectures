import Mathlib

namespace GillibertGeodesicDeletion

def SquareAdj (i j : Fin 4) : Prop :=
  j.val = (i.val+1)%4 ∨ i.val = (j.val+1)%4

def IsSquareSymmetry (p : Equiv.Perm (Fin 4)) : Prop :=
  ∀ i j, SquareAdj (p i) (p j) ↔ SquareAdj i j

instance squareAdjDecidable : DecidableRel SquareAdj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))
instance isSquareSymmetryDecidable (p : Equiv.Perm (Fin 4)) : Decidable (IsSquareSymmetry p) :=
  inferInstanceAs (Decidable (∀ i j, SquareAdj (p i) (p j) ↔ SquareAdj i j))

def squareHalfTurn : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- A transitive subgroup of square symmetries contains the half-turn:
two elements taking0 to1 and0 to2 already construct it. The finite
calculation is checked by kernel reduction, with no native oracle. -/
theorem square_generators_supply_half_turn :
    ∀ p q : Equiv.Perm (Fin 4), IsSquareSymmetry p → IsSquareSymmetry q →
      p 0 = 1 → q 0 = 2 →
      p*p = squareHalfTurn ∨ q = squareHalfTurn ∨ (p*q)*(p*q) = squareHalfTurn := by
  decide +kernel

#print axioms square_generators_supply_half_turn
end GillibertGeodesicDeletion
