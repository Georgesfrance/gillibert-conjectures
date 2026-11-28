import FairGPNormLiftSeeds
import Mathlib.Data.List.OfFn

/-! SOURCE ONLY, not compiled. Concrete table data for the already checked
GP(17,4) word. This module asserts no universal lift or Fair theorem. -/
namespace GillibertFairTraversal.GeneralizedPetersen.NormLift.GP17UniversalSeed

def word : String := "s+s+s++s++s++s+s+s+s-s++s++s++s-s+"

/-- The final constant branch only totalizes the table beyond its35 entries. -/
def pos : ℕ → Position
  | 0 => ⟨false,0,0⟩
  | 1 => ⟨true,0,0⟩
  | 2 => ⟨true,0,1⟩
  | 3 => ⟨false,0,1⟩
  | 4 => ⟨false,1,1⟩
  | 5 => ⟨true,1,1⟩
  | 6 => ⟨true,1,2⟩
  | 7 => ⟨true,1,3⟩
  | 8 => ⟨false,1,3⟩
  | 9 => ⟨false,2,3⟩
  | 10 => ⟨false,3,3⟩
  | 11 => ⟨true,3,3⟩
  | 12 => ⟨true,3,4⟩
  | 13 => ⟨true,3,5⟩
  | 14 => ⟨false,3,5⟩
  | 15 => ⟨false,4,5⟩
  | 16 => ⟨true,4,5⟩
  | 17 => ⟨true,4,6⟩
  | 18 => ⟨false,4,6⟩
  | 19 => ⟨false,5,6⟩
  | 20 => ⟨true,5,6⟩
  | 21 => ⟨true,5,5⟩
  | 22 => ⟨false,5,5⟩
  | 23 => ⟨false,6,5⟩
  | 24 => ⟨false,7,5⟩
  | 25 => ⟨true,7,5⟩
  | 26 => ⟨true,7,6⟩
  | 27 => ⟨true,7,7⟩
  | 28 => ⟨false,7,7⟩
  | 29 => ⟨false,8,7⟩
  | 30 => ⟨false,9,7⟩
  | 31 => ⟨true,9,7⟩
  | 32 => ⟨true,9,6⟩
  | 33 => ⟨false,9,6⟩
  | _ => ⟨false,10,6⟩

theorem pos_zero : pos 0 = ⟨false,0,0⟩ := rfl

theorem pos_last : pos 34 = ⟨false,10,6⟩ := rfl

theorem pos_trace : List.ofFn (fun i : Fin 35 => pos i.val) = states word := by
  decide +kernel

theorem vertex_injective :
    Function.Injective (fun i : Fin 34 => vertex 17 4 (pos i.val)) := by
  decide +kernel

/-- Includes index33, the last rim edge of the finite base cycle. -/
theorem steps (i : Fin 34) :
    pos (i.val+1) = advance (pos i.val) 's' ∨
    pos (i.val+1) = advance (pos i.val) '+' ∨
    pos (i.val+1) = advance (pos i.val) '-' := by
  revert i
  decide +kernel

theorem last_step_rim : pos 34 = advance (pos 33) '+' := by
  decide +kernel

theorem last_phase_same : (pos 33).inner = (pos 34).inner := rfl

theorem base_cycle_closes : vertex 17 4 (pos 34) = vertex 17 4 (pos 0) := by
  decide +kernel

theorem phase_changes :
    (Finset.univ.filter fun i : Fin 34 =>
      (pos (i.val+1)).inner ≠ (pos i.val).inner).card = 14 := by
  decide +kernel

/-- Removing the final rim edge leaves all14 phase changes in the open path. -/
theorem open_phase_changes :
    (Finset.univ.filter fun i : Fin 33 =>
      (pos (i.val+1)).inner ≠ (pos i.val).inner).card = 14 := by
  decide +kernel

theorem phase_changes_range :
    ((Finset.range 34).filter fun i => (pos (i+1)).inner ≠ (pos i).inner).card = 14 := by
  decide +kernel

theorem signed_norm : (pos 34).outerSum^2 + (pos 34).innerSum^2 = 8*17 := by
  decide +kernel

#print axioms pos_trace
#print axioms vertex_injective
#print axioms steps
#print axioms last_step_rim
#print axioms phase_changes
#print axioms open_phase_changes
end GillibertFairTraversal.GeneralizedPetersen.NormLift.GP17UniversalSeed
