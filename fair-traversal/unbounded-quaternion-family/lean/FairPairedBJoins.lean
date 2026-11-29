import FairPairedBFactor

namespace GillibertFairTraversal.PairedPrimeRouting
open UniformVoltage

private def shiftTrace (z : Int) (v : Trace) : Trace :=
  {v with constant := v.constant+3*z}

private theorem shift_step (z : Int) (v : Trace) (c : Nat) :
    traceStep false (shiftTrace z v) c = shiftTrace z (traceStep false v c) := by
  have h : (v.constant+3*z)%3 = v.constant%3 := by omega
  simp [shiftTrace,traceStep,h,Int.add_right_comm]
  exact ⟨rfl,rfl⟩

private theorem shift_fold (z : Int) (w : List Nat) (v : Trace) :
    w.foldl (traceStep false) (shiftTrace z v) =
      shiftTrace z (w.foldl (traceStep false) v) := by
  induction w generalizing v with
  | nil => rfl
  | cons c cs ih => simp only [List.foldl_cons,shift_step,ih]

def Bstart (m : Nat) (z : Int) : Vertex :=
  (0,((3*z)%(6*m : Int)).toNat,false)

private theorem evalFrom (m j : Nat) (hm : 0<m) (w : List Nat)
    (hw : w.all (· < 3) = true) (z : Int) :
    w.foldl (step (2*m) j false) (Bstart m z) =
      decode m (expand m j (shiftTrace z (w.foldl (traceStep false) traceOrigin))) := by
  rw [←shift_fold]
  have h := trace_fold_decodes m j hm false w
    (fun c hc => of_decide_eq_true (List.all_eq_true.mp hw c hc)) (shiftTrace z traceOrigin)
  simpa [Bstart,decode,expand,shiftTrace,traceOrigin] using h.symm

/-- At the wrap from 23 to 7, the exit at prefix 24 includes one
complete base lap. Its voltage has to be added to the next start. -/
def BjoinShift (mirror : Bool) (j i : Nat) : Int :=
  -(1+(if mirror then 1 else 2)*(j : Int)) + (if i=23 then 2+3*(j : Int) else 0)

theorem B_actual_chords (m j : Nat) (hm : 0<m) (mirror : Bool)
    (i : Nat) (hi : i=7 ∨ i=15 ∨ i=23) (z : Int) :
    let w := if mirror then Bmirror else Bword
    let dest := (i+8)%24
    step (2*m) j false (((w.take (i+1)).foldl (step (2*m) j false) (Bstart m z))) 1 =
      (w.take dest).foldl (step (2*m) j false) (Bstart m (z+BjoinShift mirror j i)) := by
  dsimp only
  let w := if mirror then Bmirror else Bword
  let left := w.take (i+1) ++ [1]
  let right := w.take ((i+8)%24)
  suffices result : left.foldl (step (2*m) j false) (Bstart m z) =
    right.foldl (step (2*m) j false) (Bstart m (z+BjoinShift mirror j i))
    from (by simpa only [left,right,w,List.foldl_append,List.foldl_cons,List.foldl_nil] using result)
  have finite : left.all (· < 3) = true ∧ right.all (· < 3) = true := by
    rcases hi with rfl|rfl|rfl <;> cases mirror <;> decide
  rw [evalFrom m j hm left finite.1,evalFrom m j hm right finite.2]
  apply congrArg (decode m)
  rcases hi with rfl|rfl|rfl <;> cases mirror <;>
    simp +decide [left,right,w,BjoinShift,shiftTrace,expand,Bword,Bmirror,digits,traceStep,traceOrigin] <;> omega

#print axioms B_actual_chords

/-- Multiplication by 3 (or -3 in the mirror) recovers one unit of
component progress, including the extra lap on the wrap chord. -/
theorem B_chord_unit (d : Int) (j i : Nat) (hd : d ∣ 2+3*(j : Int)) (mirror : Bool) :
    d ∣ (if mirror then -3 else 3)*BjoinShift mirror j i - 1 := by
  obtain ⟨k,hk⟩ := hd
  cases mirror <;> by_cases hi : i=23 <;> simp [BjoinShift,hi]
  · exact ⟨k,by grind⟩
  · exact ⟨-2*k,by grind⟩
  · exact ⟨-2*k,by grind⟩
  · exact ⟨k,by grind⟩

#print axioms B_chord_unit

def Bport (n : Nat) := 7+8*(n%3)

def Bowner (mirror : Bool) (j : Nat) : Nat → Int
  | 0 => 0
  | n+1 => Bowner mirror j n + BjoinShift mirror j (Bport n)

theorem B_ports_follow (n : Nat) :
    (Bport n=7 ∨ Bport n=15 ∨ Bport n=23) ∧ Bport (n+1)=(Bport n+8)%24 := by
  unfold Bport
  omega

theorem B_owners_distinct {d : Nat} (j : Nat) (hd : (d : Int) ∣ 2+3*(j : Int))
    (mirror : Bool) (a b : Fin d)
    (same : (d : Int) ∣ Bowner mirror j a.val - Bowner mirror j b.val) : a=b := by
  let s : Int := if mirror then -3 else 3
  have invariant (n : Nat) : (d : Int) ∣ s*Bowner mirror j n - n := by
    induction n with
    | zero => simp [Bowner]
    | succ n ih =>
      obtain ⟨k,hk⟩ := ih
      obtain ⟨l,hl⟩ := B_chord_unit d j (Bport n) hd mirror
      change s*BjoinShift mirror j (Bport n)-1 = _ at hl
      exact ⟨k+l,by simp only [Bowner,Int.natCast_succ]; grind⟩
  obtain ⟨k,hk⟩ := invariant a.val
  obtain ⟨l,hl⟩ := invariant b.val
  obtain ⟨u,hu⟩ := same
  have diff : (d : Int) ∣ (a.val : Int)-b.val := ⟨s*u-k+l,by grind⟩
  have h := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd diff)
  have ha : (a.val : Int)<d := by exact_mod_cast a.isLt
  have hb : (b.val : Int)<d := by exact_mod_cast b.isLt
  rw [Int.emod_eq_of_lt (by omega) ha,Int.emod_eq_of_lt (by omega) hb] at h
  exact Fin.ext (by omega)

#print axioms B_owners_distinct
end GillibertFairTraversal.PairedPrimeRouting
