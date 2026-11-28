import FairGPNormLiftSeeds

namespace GillibertFairTraversal.GeneralizedPetersen.NormLift.GP29UniversalSeed

/-- A cyclic rotation of the GP(29,12) certificate with a final rim step. -/
def pos : ℕ → Position
  | 0 => ⟨false,0,0⟩
  | 1 => ⟨false,-1,0⟩
  | 2 => ⟨false,-2,0⟩
  | 3 => ⟨true,-2,0⟩
  | 4 => ⟨true,-2,-1⟩
  | 5 => ⟨false,-2,-1⟩
  | 6 => ⟨false,-1,-1⟩
  | 7 => ⟨true,-1,-1⟩
  | 8 => ⟨true,-1,0⟩
  | 9 => ⟨true,-1,1⟩
  | 10 => ⟨true,-1,2⟩
  | 11 => ⟨false,-1,2⟩
  | 12 => ⟨false,-2,2⟩
  | 13 => ⟨false,-3,2⟩
  | 14 => ⟨false,-4,2⟩
  | 15 => ⟨true,-4,2⟩
  | 16 => ⟨true,-4,3⟩
  | 17 => ⟨false,-4,3⟩
  | 18 => ⟨false,-5,3⟩
  | 19 => ⟨true,-5,3⟩
  | 20 => ⟨true,-5,2⟩
  | 21 => ⟨false,-5,2⟩
  | 22 => ⟨false,-6,2⟩
  | 23 => ⟨false,-7,2⟩
  | 24 => ⟨true,-7,2⟩
  | 25 => ⟨true,-7,3⟩
  | 26 => ⟨true,-7,4⟩
  | 27 => ⟨false,-7,4⟩
  | 28 => ⟨false,-8,4⟩
  | 29 => ⟨false,-9,4⟩
  | 30 => ⟨true,-9,4⟩
  | 31 => ⟨true,-9,5⟩
  | 32 => ⟨true,-9,6⟩
  | 33 => ⟨false,-9,6⟩
  | 34 => ⟨false,-10,6⟩
  | 35 => ⟨true,-10,6⟩
  | 36 => ⟨true,-10,5⟩
  | 37 => ⟨true,-10,4⟩
  | 38 => ⟨false,-10,4⟩
  | 39 => ⟨false,-11,4⟩
  | 40 => ⟨true,-11,4⟩
  | 41 => ⟨true,-11,3⟩
  | 42 => ⟨true,-11,2⟩
  | 43 => ⟨false,-11,2⟩
  | 44 => ⟨false,-10,2⟩
  | 45 => ⟨true,-10,2⟩
  | 46 => ⟨true,-10,3⟩
  | 47 => ⟨false,-10,3⟩
  | 48 => ⟨false,-11,3⟩
  | 49 => ⟨false,-12,3⟩
  | 50 => ⟨true,-12,3⟩
  | 51 => ⟨true,-12,4⟩
  | 52 => ⟨false,-12,4⟩
  | 53 => ⟨false,-13,4⟩
  | 54 => ⟨true,-13,4⟩
  | 55 => ⟨true,-13,5⟩
  | 56 => ⟨true,-13,6⟩
  | 57 => ⟨false,-13,6⟩
  | _ => ⟨false,-14,6⟩

theorem vertex_injective :
    Function.Injective (fun i : Fin 58 => vertex 29 12 (pos i.val)) := by
  decide +kernel

theorem steps (i : Fin 58) :
    pos (i.val+1) = advance (pos i.val) 's' ∨
    pos (i.val+1) = advance (pos i.val) '+' ∨
    pos (i.val+1) = advance (pos i.val) '-' := by
  revert i
  decide +kernel

#print axioms vertex_injective
#print axioms steps
end GillibertFairTraversal.GeneralizedPetersen.NormLift.GP29UniversalSeed
