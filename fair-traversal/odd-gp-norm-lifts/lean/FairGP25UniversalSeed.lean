import FairGPNormLiftSeeds

namespace GillibertFairTraversal.GeneralizedPetersen.NormLift.GP25UniversalSeed

/-- Integer lift of the period used by seed25, including its endpoint. -/
def pos : ℕ → Position
  | 0 => ⟨false,0,0⟩
  | 1 => ⟨true,0,0⟩
  | 2 => ⟨true,0,1⟩
  | 3 => ⟨false,0,1⟩
  | 4 => ⟨false,1,1⟩
  | 5 => ⟨true,1,1⟩
  | 6 => ⟨true,1,2⟩
  | 7 => ⟨false,1,2⟩
  | 8 => ⟨false,2,2⟩
  | 9 => ⟨false,3,2⟩
  | 10 => ⟨true,3,2⟩
  | 11 => ⟨true,3,3⟩
  | 12 => ⟨false,3,3⟩
  | 13 => ⟨false,2,3⟩
  | 14 => ⟨false,1,3⟩
  | 15 => ⟨true,1,3⟩
  | 16 => ⟨true,1,4⟩
  | 17 => ⟨false,1,4⟩
  | 18 => ⟨false,2,4⟩
  | 19 => ⟨false,3,4⟩
  | 20 => ⟨true,3,4⟩
  | 21 => ⟨true,3,5⟩
  | 22 => ⟨false,3,5⟩
  | 23 => ⟨false,4,5⟩
  | 24 => ⟨true,4,5⟩
  | 25 => ⟨true,4,6⟩
  | 26 => ⟨false,4,6⟩
  | 27 => ⟨false,3,6⟩
  | 28 => ⟨true,3,6⟩
  | 29 => ⟨true,3,7⟩
  | 30 => ⟨false,3,7⟩
  | 31 => ⟨false,4,7⟩
  | 32 => ⟨true,4,7⟩
  | 33 => ⟨true,4,8⟩
  | 34 => ⟨false,4,8⟩
  | 35 => ⟨false,3,8⟩
  | 36 => ⟨true,3,8⟩
  | 37 => ⟨true,3,9⟩
  | 38 => ⟨true,3,10⟩
  | 39 => ⟨true,3,11⟩
  | 40 => ⟨true,3,12⟩
  | 41 => ⟨false,3,12⟩
  | 42 => ⟨false,2,12⟩
  | 43 => ⟨true,2,12⟩
  | 44 => ⟨true,2,13⟩
  | 45 => ⟨false,2,13⟩
  | 46 => ⟨false,3,13⟩
  | 47 => ⟨true,3,13⟩
  | 48 => ⟨true,3,14⟩
  | 49 => ⟨false,3,14⟩
  | _ => ⟨false,2,14⟩

theorem vertex_injective :
    Function.Injective (fun i : Fin 50 => vertex 25 7 (pos i.val)) := by
  decide +kernel

theorem steps (i : Fin 50) :
    pos (i.val+1) = advance (pos i.val) 's' ∨
    pos (i.val+1) = advance (pos i.val) '+' ∨
    pos (i.val+1) = advance (pos i.val) '-' := by
  revert i
  decide +kernel

#print axioms vertex_injective
#print axioms steps
end GillibertFairTraversal.GeneralizedPetersen.NormLift.GP25UniversalSeed
