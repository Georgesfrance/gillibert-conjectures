import FairPairedQuaternionBRow

namespace GillibertFairTraversal.QuaternionBRowChart
open PairedPrimeRouting PairedPhysicalLift CyclicLift PairedBRowChart UniformVoltage

theorem B_pair_return (m j : Nat) (hm : 0<m) (mirror : Bool) :
    (chosenWord mirror).foldl (step (2*m) j true) origin=
      (0,(3*(2+3*j))%(6*m),false) := by
  have trace : (chosenWord mirror).foldl (traceStep true) traceOrigin=
      ⟨0,6,3,if mirror then 6 else 4,false⟩ := by cases mirror <;> decide
  have valid : (chosenWord mirror).all (· < 3)=true := by cases mirror <;> decide
  have h := trace_fold_decodes m j hm true (chosenWord mirror)
    (fun c hc => of_decide_eq_true (List.all_eq_true.mp valid c hc)) traceOrigin
  rw [trace] at h
  have start : UniformVoltage.decode m (expand m j traceOrigin)=origin := by
    simp [UniformVoltage.decode,expand,traceOrigin,origin]
  rw [start] at h
  rw [←h]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · change ((6+3*(j : Int)*3+3*m*(if mirror then 6 else 4))%(6*m : Int)).toNat=
        (3*(2+3*j))%(6*m)
      have hn : 6+3*(j : Int)*3+3*m*(if mirror then 6 else 4)=
          ((3*(2+3*j) : Nat) : Int)+(6*m : Int)*(if mirror then 3 else 2) := by
        cases mirror <;> simp only [Bool.false_eq_true,if_false,if_true,Int.natCast_mul,Int.natCast_add] <;> grind
      rw [hn,Int.add_mul_emod_self_left]
      exact congrArg Int.toNat (Int.natCast_emod (3*(2+3*j)) (6*m)).symm
    · rfl

theorem B_full_zero_return (m j : Nat) (hm : 0<m) (mirror : Bool) :
    physicalPrefix (2*m) j (by omega) true (by decide : 0<24) (letter24 mirror)
      (zeroPhysical (2*m) (by omega)) 24=
      start24 (fmod (2*m) (2+3*j) (by omega)) := by
  apply Subtype.ext
  rw [physicalPrefix_eq_word_fold,letter24_word]
  change (chosenWord mirror).foldl (step (2*m) j true) origin=_
  rw [B_pair_return m j hm mirror]
  change (0,(3*(2+3*j))%(6*m),false)=(0,3*((2+3*j)%(2*m)),false)
  rw [show 6*m=3*(2*m) by omega,Nat.mul_mod_mul_left]

theorem B_full_return (m j : Nat) (hm : 0<m) (mirror : Bool) (owner : Fin (2*m)) :
    physicalPrefix (2*m) j (Nat.mul_pos (by decide : 0<2) hm) true (by decide : 0<24)
      (letter24 mirror) (start24 owner) 24=
      start24 (addMod (2*m) (Nat.mul_pos (by decide : 0<2) hm) owner (2+3*j)) := by
  rw [start24_as_shift (2*m) (Nat.mul_pos (by decide : 0<2) hm) owner,
    physicalPrefix_shift3,B_full_zero_return m j hm mirror,
    shift3_start24 (2*m) (Nat.mul_pos (by decide : 0<2) hm) owner.val
      (fmod (2*m) (2+3*j) (Nat.mul_pos (by decide : 0<2) hm))]
  apply congrArg start24
  apply Fin.ext
  change (((2+3*j)%(2*m))+owner.val)%(2*m)=(owner.val+(2+3*j))%(2*m)
  simp only [Nat.add_mod,Nat.mod_mod,Nat.add_comm]


theorem Brow_successor (m j : Nat) (hm : 0<m) (mirror : Bool) (owner : Fin (2*m)) (i : Fin 24) :
    physicalStep (2*m) j (Nat.mul_pos (by decide : 0<2) hm) true
      (Brow m j hm mirror (owner,i)) (letter24 mirror i)=
      Brow m j hm mirror
        ((if i.val+1<24 then owner else addMod (2*m) (Nat.mul_pos (by decide : 0<2) hm) owner (2+3*j)),
          fmod 24 (i.val+1) (by decide)) := by
  have hn : physicalStep (2*m) j (Nat.mul_pos (by decide : 0<2) hm) true
      (Brow m j hm mirror (owner,i)) (letter24 mirror i)=
      physicalPrefix (2*m) j (Nat.mul_pos (by decide : 0<2) hm) true (by decide : 0<24)
        (letter24 mirror) (start24 owner) (i.val+1) := by
    simp only [Brow,physicalPrefix,fmod_fin_val]
  rw [hn]
  by_cases hi : i.val+1<24
  . rw [if_pos hi]
    unfold Brow
    have hv : (fmod 24 (i.val+1) (by decide)).val=i.val+1 := Nat.mod_eq_of_lt hi
    rw [hv]
  . rw [if_neg hi]
    have hx : i.val+1=24 := by have := i.isLt; omega
    rw [hx]
    change physicalPrefix (2*m) j (Nat.mul_pos (by decide : 0<2) hm) true (by decide : 0<24)
      (letter24 mirror) (start24 owner) 24=start24 _
    exact B_full_return m j hm mirror owner

#print axioms B_pair_return
#print axioms B_full_return
#print axioms Brow_successor
end GillibertFairTraversal.QuaternionBRowChart
