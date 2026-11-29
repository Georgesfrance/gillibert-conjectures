import FairPairedBJoins

namespace GillibertFairTraversal.PairedPrimeRouting.QuaternionB
open UniformVoltage

private def shiftTrace (z : Int) (v : Trace) : Trace :=
  {v with constant := v.constant+3*z}

private theorem shift_step (z : Int) (v : Trace) (c : Nat) :
    traceStep true (shiftTrace z v) c = shiftTrace z (traceStep true v c) := by
  have h : (v.constant+3*z)%3 = v.constant%3 := by omega
  simp [shiftTrace,traceStep,h,Int.add_right_comm]
  exact ⟨rfl,rfl⟩

private theorem shift_fold (z : Int) (w : List Nat) (v : Trace) :
    w.foldl (traceStep true) (shiftTrace z v) =
      shiftTrace z (w.foldl (traceStep true) v) := by
  induction w generalizing v with
  | nil => rfl
  | cons c cs ih => simp only [List.foldl_cons,shift_step,ih]

abbrev Bstart := GillibertFairTraversal.PairedPrimeRouting.Bstart

private theorem evalFrom (m j : Nat) (hm : 0<m) (w : List Nat)
    (hw : w.all (· < 3) = true) (z : Int) :
    w.foldl (step (2*m) j true) (Bstart m z) =
      decode m (expand m j (shiftTrace z (w.foldl (traceStep true) traceOrigin))) := by
  rw [←shift_fold]
  have h := trace_fold_decodes m j hm true w
    (fun c hc => of_decide_eq_true (List.all_eq_true.mp hw c hc)) (shiftTrace z traceOrigin)
  simpa [Bstart,PairedPrimeRouting.Bstart,decode,expand,shiftTrace,traceOrigin] using h.symm

/-- At the wrap from 23 to 7, the exit at prefix 24 includes one
complete base lap. Its voltage has to be added to the next start. -/
def joinShift (m : Nat) (mirror : Bool) (j i : Nat) : Int :=
  -(1+(if mirror then 1 else 2)*(j : Int)+(if mirror then 2 else 1)*(m : Int)) +
    (if i=23 then 2+3*(j : Int)+(if mirror then 6 else 4)*(m : Int) else 0)

theorem actual_chords (m j : Nat) (hm : 0<m) (mirror : Bool)
    (i : Nat) (hi : i=7 ∨ i=15 ∨ i=23) (z : Int) :
    let w := if mirror then Bmirror else Bword
    let dest := (i+8)%24
    step (2*m) j true (((w.take (i+1)).foldl (step (2*m) j true) (Bstart m z))) 1 =
      (w.take dest).foldl (step (2*m) j true) (Bstart m (z+joinShift m mirror j i)) := by
  dsimp only
  let w := if mirror then Bmirror else Bword
  let left := w.take (i+1) ++ [1]
  let right := w.take ((i+8)%24)
  suffices result : left.foldl (step (2*m) j true) (Bstart m z) =
    right.foldl (step (2*m) j true) (Bstart m (z+joinShift m mirror j i))
    from (by simpa only [left,right,w,List.foldl_append,List.foldl_cons,List.foldl_nil] using result)
  have finite : left.all (· < 3) = true ∧ right.all (· < 3) = true := by
    rcases hi with rfl|rfl|rfl <;> cases mirror <;> decide
  rw [evalFrom m j hm left finite.1,evalFrom m j hm right finite.2]
  apply congrArg (decode m)
  rcases hi with rfl|rfl|rfl <;> cases mirror <;>
    simp +decide [left,right,w,joinShift,shiftTrace,expand,Bword,Bmirror,digits,traceStep,traceOrigin] <;> omega

#print axioms actual_chords

def progressCoefficient (m : Nat) (mirror : Bool) : Int := if mirror then -3 else 3+9*m

theorem chord_unit (d : Int) (m j i : Nat) (heven : m%2=0)
    (hdq : d ∣ 2*(m : Int)) (hdu : d ∣ 2+3*(j : Int)) (mirror : Bool) :
    d ∣ progressCoefficient m mirror*joinShift m mirror j i-1 := by
  obtain ⟨l,hl⟩ := hdq
  obtain ⟨k,hk⟩ := hdu
  have hm : (m : Int)=2*((m/2 : Nat) : Int) := by omega
  cases mirror <;> by_cases hi : i=23 <;> simp [progressCoefficient,joinShift,hi]
  · refine ⟨-2*k*(1+3*m)-9*l*((m/2 : Nat) : Int)+(3+9*m)*(k+2*l),?_⟩
    grind
  · refine ⟨-2*k*(1+3*m)-9*l*((m/2 : Nat) : Int),?_⟩
    grind
  · refine ⟨-2*k-6*l,?_⟩
    grind
  · refine ⟨k+3*l,?_⟩
    grind

def owner (m : Nat) (mirror : Bool) (j : Nat) : Nat → Int
  | 0 => 0
  | n+1 => owner m mirror j n+joinShift m mirror j (Bport n)

theorem owners_distinct {d : Nat} (m j : Nat) (heven : m%2=0)
    (hdq : (d : Int) ∣ 2*(m : Int)) (hdu : (d : Int) ∣ 2+3*(j : Int))
    (mirror : Bool) (a b : Fin d)
    (same : (d : Int) ∣ owner m mirror j a.val-owner m mirror j b.val) : a=b := by
  let s := progressCoefficient m mirror
  have invariant (n : Nat) : (d : Int) ∣ s*owner m mirror j n-n := by
    induction n with
    | zero => simp [owner]
    | succ n ih =>
      obtain ⟨k,hk⟩ := ih
      obtain ⟨l,hl⟩ := chord_unit d m j (Bport n) heven hdq hdu mirror
      exact ⟨k+l,by simp only [owner,Int.natCast_succ]; grind⟩
  obtain ⟨k,hk⟩ := invariant a.val
  obtain ⟨l,hl⟩ := invariant b.val
  obtain ⟨u,hu⟩ := same
  have diff : (d : Int) ∣ (a.val : Int)-b.val := ⟨s*u-k+l,by grind⟩
  have h := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd diff)
  have ha : (a.val : Int)<d := by exact_mod_cast a.isLt
  have hb : (b.val : Int)<d := by exact_mod_cast b.isLt
  rw [Int.emod_eq_of_lt (by omega) ha,Int.emod_eq_of_lt (by omega) hb] at h
  exact Fin.ext (by omega)

#print axioms chord_unit
#print axioms owners_distinct

end GillibertFairTraversal.PairedPrimeRouting.QuaternionB
