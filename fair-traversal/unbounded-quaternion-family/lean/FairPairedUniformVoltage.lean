import FairPairedPrimeRouting

namespace GillibertFairTraversal.PairedPrimeRouting.UniformVoltage

set_option maxRecDepth 16000

abbrev RawVertex := Nat × Int × Bool

def decode (n : Nat) (v : RawVertex) : Vertex :=
  (v.1, (v.2.1 % (6*n : Int)).toNat, v.2.2)

def rawStep (n j : Nat) (quat : Bool) (v : RawVertex) (c : Nat) : RawVertex :=
  let (x,h,b) := v
  let y := 1+(h%3).toNat
  let neg := b != (x != 0 && (x == y || y != 1+x%3))
  let carry : Int := if quat && c == 2 && neg then 3*n else 0
  let inc : Int := if c == 0 then 0 else if c == 1 then -1 else 3*j
  (if c == 2 then x ^^^ y else x, h+carry+(if b then -inc else inc), !b)

private theorem cast_decode_height (n : Nat) (hn : 0 < n) (h : Int) :
    (((h % (6*n : Int)).toNat : Nat) : Int) = h % (6*n : Int) := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

private theorem decode_phase (n : Nat) (hn : 0 < n) (h : Int) :
    (h % (6*n : Int)).toNat % 3 = (h%3).toNat := by
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod, cast_decode_height n hn,
    Int.toNat_of_nonneg (Int.emod_nonneg h (by decide))]
  exact Int.emod_emod_of_dvd h ⟨2*n, by omega⟩

private theorem decode_add (n : Nat) (hn : 0 < n) (h z : Int) (k : Nat)
    (hz : (k : Int) % (6*n : Int) = z % (6*n : Int)) :
    ((h+z) % (6*n : Int)).toNat = ((h % (6*n : Int)).toNat+k)%(6*n) := by
  apply Int.ofNat_inj.mp
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
    Int.natCast_emod, Int.natCast_add, cast_decode_height n hn]
  change (h+z)%(6*n : Int) = (h%(6*n : Int)+(k : Int))%(6*n : Int)
  calc
    (h+z)%(6*n : Int) = (h%(6*n : Int)+z%(6*n : Int))%(6*n : Int) :=
      Int.add_emod _ _ _
    _ = (h%(6*n : Int)+(k : Int)%(6*n : Int))%(6*n : Int) := by rw [hz]
    _ = (h%(6*n : Int)+(k : Int))%(6*n : Int) := Int.add_emod_emod _ _ _

private theorem decode_plus (n : Nat) (hn : 0 < n) (h : Int) (d k : Nat) :
    ((h+d+k)%(6*n : Int)).toNat = ((h%(6*n : Int)).toNat+d+k)%(6*n) := by
  simpa only [Int.natCast_add, Int.add_assoc, Nat.add_assoc] using
    decode_add n hn h (d+k) (d+k) rfl

private theorem decode_minus (n : Nat) (hn : 0 < n) (h : Int) (d k : Nat) :
    ((h+d-(k : Int))%(6*n : Int)).toNat =
      ((h%(6*n : Int)).toNat+d+(6*n-k%(6*n)))%(6*n) := by
  have hk : k%(6*n) ≤ 6*n := Nat.le_of_lt (Nat.mod_lt _ (by omega))
  have hneg : ( -((k : Int)%(6*n : Int)))%(6*n : Int) =
      (-(k : Int))%(6*n : Int) := by
    calc
      _ = ((6*n : Int)-(k : Int)%(6*n : Int))%(6*n : Int) := Int.neg_emod_eq_sub_emod
      _ = ((6*n : Int)-(k : Int))%(6*n : Int) := by
        rw [Int.sub_emod (6*n : Int) ((k : Int)%(6*n : Int)),
          Int.sub_emod (6*n : Int) (k : Int)]
        simp only [Int.emod_emod]
      _ = _ := Int.neg_emod_eq_sub_emod.symm
  have hz : ((d+(6*n-k%(6*n)) : Nat) : Int) % (6*n : Int) =
      ((d : Int)-(k : Int))%(6*n : Int) := by
    rw [Int.natCast_add, Int.ofNat_sub hk, Int.natCast_emod]
    change ((d : Int)+((6*n : Int)-(k : Int)%(6*n : Int)))%(6*n : Int) = _
    simp [Int.add_emod, Int.sub_eq_add_neg, hneg]
  simpa only [Int.add_sub_assoc, Nat.add_assoc] using
    decode_add n hn h ((d : Int)-(k : Int)) (d+(6*n-k%(6*n))) hz

theorem raw_step_decodes (n j : Nat) (hn : 0 < n) (quat : Bool)
    (v : RawVertex) (c : Nat) (hc : c < 3) :
    decode n (rawStep n j quat v c) = step (2*n) j quat (decode n v) c := by
  obtain ⟨x,h,b⟩ := v
  have hp := decode_phase n hn h
  have hh := cast_decode_height n hn h
  have hm : (3*(2*n) : Nat) = 6*n := by omega
  have hhalf : 6*n/2 = 3*n := by omega
  have hinc : (3*j % (6*n) : Nat) < 6*n := Nat.mod_lt _ (by omega)
  have hsmall : (h%(6*n : Int)).toNat < 6*n := by
    have := Int.emod_lt_of_pos h (show (0 : Int) < 6*n by omega)
    omega
  unfold decode rawStep step
  dsimp only
  rw [hm,hhalf,hp]
  cases hs : (x != 0 && (x == 1+(h%3).toNat || 1+(h%3).toNat != 1+x%3)) <;>
    rcases (show c=0 ∨ c=1 ∨ c=2 by omega) with rfl | rfl | rfl <;>
    cases b <;> cases quat <;> simp
  all_goals first
    | exact (Nat.mod_eq_of_lt hsmall).symm
    | simpa [show 6*n-(6*n-1)=1 by omega] using decode_plus n hn h 0 1
    | simpa using decode_plus n hn h 0 (3*j)
    | simpa using decode_plus n hn h (3*n) (3*j)
    | simpa [Int.sub_eq_add_neg, Nat.mod_eq_of_lt (show 1<6*n by omega)] using
        decode_minus n hn h 0 1
    | simpa [Int.sub_eq_add_neg] using decode_minus n hn h 0 (3*j)
    | simpa [Int.sub_eq_add_neg] using decode_minus n hn h (3*n) (3*j)

structure Trace where
  row : Nat
  constant : Int
  parameter : Int
  halfTurn : Int
  odd : Bool
  deriving DecidableEq

def traceOrigin : Trace := ⟨0,0,0,0,false⟩

def traceStep (quat : Bool) (v : Trace) (c : Nat) : Trace :=
  let y := 1+(v.constant%3).toNat
  let neg := v.odd != (v.row != 0 && (v.row == y || y != 1+v.row%3))
  ⟨if c == 2 then v.row ^^^ y else v.row,
   v.constant+(if c == 1 then (if v.odd then 1 else -1) else 0),
   v.parameter+(if c == 2 then (if v.odd then -1 else 1) else 0),
   v.halfTurn+(if quat && c == 2 && neg then 1 else 0), !v.odd⟩

def expand (n j : Nat) (v : Trace) : RawVertex :=
  (v.row, v.constant+3*(j : Int)*v.parameter+3*(n : Int)*v.halfTurn, v.odd)

theorem trace_step_expands (n j : Nat) (quat : Bool) (v : Trace)
    (c : Nat) (hc : c < 3) :
    expand n j (traceStep quat v c) = rawStep n j quat (expand n j v) c := by
  obtain ⟨x,a,d,k,b⟩ := v
  have hphase : (a+3*(j : Int)*d+3*(n : Int)*k)%3 = a%3 := by
    simp [Int.add_emod, Int.mul_emod]
  unfold expand traceStep rawStep
  dsimp only
  rw [hphase]
  cases hs : (x != 0 && (x == 1+(a%3).toNat || 1+(a%3).toNat != 1+x%3)) <;>
    rcases (show c=0 ∨ c=1 ∨ c=2 by omega) with rfl | rfl | rfl <;>
    cases b <;> cases quat <;> simp [Int.mul_add] <;> omega

theorem trace_fold_decodes (n j : Nat) (hn : 0 < n) (quat : Bool)
    (w : List Nat) (hw : ∀ c ∈ w, c < 3) (v : Trace) :
    decode n (expand n j (w.foldl (traceStep quat) v)) =
      w.foldl (step (2*n) j quat) (decode n (expand n j v)) := by
  induction w generalizing v with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.foldl_cons]
    rw [ih (by intro k hk; exact hw k (List.mem_cons_of_mem c hk))]
    rw [trace_step_expands n j quat v c (hw c (by simp)),
      raw_step_decodes n j hn quat _ c (hw c (by simp))]

theorem trace_C (quat : Bool) :
    (digits C).foldl (traceStep quat) traceOrigin =
      ⟨0,18,0,if quat then 5 else 0,false⟩ := by cases quat <;> decide

theorem trace_E (quat : Bool) :
    (digits E).foldl (traceStep quat) traceOrigin =
      ⟨0,18,16,if quat then 8 else 0,false⟩ := by cases quat <;> decide

theorem trace_H1 (quat : Bool) :
    (digits H1).foldl (traceStep quat) traceOrigin =
      ⟨0,18,-4,if quat then 5 else 0,false⟩ := by cases quat <;> decide

theorem trace_H2 (quat : Bool) :
    (digits H2).foldl (traceStep quat) traceOrigin =
      ⟨0,18,10,if quat then 7 else 0,false⟩ := by cases quat <;> decide

theorem trace_H3 (quat : Bool) :
    (digits H3).foldl (traceStep quat) traceOrigin =
      ⟨0,21,3,if quat then 4 else 0,false⟩ := by cases quat <;> decide

private theorem valid_digits (w : List Nat) (hw : w.all (· < 3) = true) :
    ∀ c ∈ w, c < 3 := by
  intro c hc
  exact of_decide_eq_true ((List.all_eq_true.mp hw) c hc)

private theorem physical_of_trace (n j : Nat) (hn : 0 < n) (quat : Bool)
    (w : List Nat) (hw : w.all (· < 3) = true) (t : Trace)
    (ht : w.foldl (traceStep quat) traceOrigin = t) :
    w.foldl (step (2*n) j quat) origin = decode n (expand n j t) := by
  have h := trace_fold_decodes n j hn quat w (valid_digits w hw) traceOrigin
  rw [ht] at h
  simpa [decode, expand, traceOrigin, origin] using h.symm

private theorem carry5 (n : Nat) (x : Int) :
    (x+3*(n : Int)*5)%(6*n : Int) = (x+3*n)%(6*n : Int) := by
  have heq : x+3*(n : Int)*5 = (x+3*n)+(6*n)*2 := by omega
  rw [heq]
  simp

private theorem carry7 (n : Nat) (x : Int) :
    (x+3*(n : Int)*7)%(6*n : Int) = (x+3*n)%(6*n : Int) := by
  have heq : x+3*(n : Int)*7 = (x+3*n)+(6*n)*3 := by omega
  rw [heq]
  simp

private theorem carry8 (n : Nat) (x : Int) :
    (x+3*(n : Int)*8)%(6*n : Int) = x%(6*n : Int) := by
  have heq : x+3*(n : Int)*8 = x+(6*n)*4 := by omega
  rw [heq]
  simp

private theorem carry4 (n : Nat) (x : Int) :
    (x+3*(n : Int)*4)%(6*n : Int) = x%(6*n : Int) := by
  have heq : x+3*(n : Int)*4 = x+(6*n)*2 := by omega
  rw [heq]
  simp

theorem physical_C_voltage (n j : Nat) (hn : 0 < n) (quat : Bool) :
    (digits C).foldl (step (2*n) j quat) origin =
      (0, ((18+(if quat then 3*(n : Int) else 0))%(6*n : Int)).toNat, false) := by
  have h := physical_of_trace n j hn quat (digits C) (by decide) _ (trace_C quat)
  rw [h]
  cases quat <;> simp [decode, expand, carry5]

theorem physical_E_voltage (n j : Nat) (hn : 0 < n) (quat : Bool) :
    (digits E).foldl (step (2*n) j quat) origin =
      (0, ((18+48*(j : Int))%(6*n : Int)).toNat, false) := by
  have h := physical_of_trace n j hn quat (digits E) (by decide) _ (trace_E quat)
  rw [h]
  have heq : 3*(j : Int)*16 = 48*j := by omega
  cases quat <;> simp [decode, expand, carry8, heq]

theorem physical_H1_voltage (n j : Nat) (hn : 0 < n) (quat : Bool) :
    (digits H1).foldl (step (2*n) j quat) origin =
      (0, ((18-12*(j : Int)+(if quat then 3*(n : Int) else 0))%(6*n : Int)).toNat,
        false) := by
  have h := physical_of_trace n j hn quat (digits H1) (by decide) _ (trace_H1 quat)
  rw [h]
  have heq : 3*(j : Int)*(-4) = -(12*j) := by omega
  cases quat <;> simp [decode, expand, carry5, heq, Int.sub_eq_add_neg]

theorem physical_H2_voltage (n j : Nat) (hn : 0 < n) (quat : Bool) :
    (digits H2).foldl (step (2*n) j quat) origin =
      (0, ((18+30*(j : Int)+(if quat then 3*(n : Int) else 0))%(6*n : Int)).toNat,
        false) := by
  have h := physical_of_trace n j hn quat (digits H2) (by decide) _ (trace_H2 quat)
  rw [h]
  have heq : 3*(j : Int)*10 = 30*j := by omega
  cases quat <;> simp [decode, expand, carry7, heq]

theorem physical_H3_voltage (n j : Nat) (hn : 0 < n) (quat : Bool) :
    (digits H3).foldl (step (2*n) j quat) origin =
      (0, ((21+9*(j : Int))%(6*n : Int)).toNat, false) := by
  have h := physical_of_trace n j hn quat (digits H3) (by decide) _ (trace_H3 quat)
  rw [h]
  have heq : 3*(j : Int)*3 = 9*j := by omega
  cases quat <;> simp [decode, expand, carry4, heq]

/-- Uniform physical endpoints for every positive even q and every natural j.
No normalization of j, primality, split hypothesis or finite modulus test. -/
theorem physical_even_voltages (q j : Nat) (hq : 0 < q) (heven : q%2=0)
    (quat : Bool) :
    (digits C).foldl (step q j quat) origin =
      (0, ((18+(if quat then ((3*q/2 : Nat) : Int) else 0))%(3*(q : Int))).toNat,false) ∧
    (digits E).foldl (step q j quat) origin =
      (0, ((18+48*(j : Int))%(3*(q : Int))).toNat,false) ∧
    (digits H1).foldl (step q j quat) origin =
      (0, ((18-12*(j : Int)+(if quat then ((3*q/2 : Nat) : Int) else 0))%(3*(q : Int))).toNat,false) ∧
    (digits H2).foldl (step q j quat) origin =
      (0, ((18+30*(j : Int)+(if quat then ((3*q/2 : Nat) : Int) else 0))%(3*(q : Int))).toNat,false) ∧
    (digits H3).foldl (step q j quat) origin =
      (0, ((21+9*(j : Int))%(3*(q : Int))).toNat,false) := by
  have hn : 0 < q/2 := by omega
  have hqq : 2*(q/2)=q := by omega
  have hm : (6*(q/2 : Nat) : Int) = 3*(q : Int) := by omega
  have hh : (3*(q/2 : Nat) : Int) = ((3*q/2 : Nat) : Int) := by omega
  simpa only [hqq, hm, hh] using
    And.intro (physical_C_voltage (q/2) j hn quat)
      (And.intro (physical_E_voltage (q/2) j hn quat)
        (And.intro (physical_H1_voltage (q/2) j hn quat)
          (And.intro (physical_H2_voltage (q/2) j hn quat)
            (physical_H3_voltage (q/2) j hn quat))))

#print axioms raw_step_decodes
#print axioms trace_step_expands
#print axioms trace_fold_decodes
#print axioms trace_C
#print axioms trace_E
#print axioms trace_H1
#print axioms trace_H2
#print axioms trace_H3
#print axioms physical_C_voltage
#print axioms physical_E_voltage
#print axioms physical_H1_voltage
#print axioms physical_H2_voltage
#print axioms physical_H3_voltage
#print axioms physical_even_voltages

end GillibertFairTraversal.PairedPrimeRouting.UniformVoltage
