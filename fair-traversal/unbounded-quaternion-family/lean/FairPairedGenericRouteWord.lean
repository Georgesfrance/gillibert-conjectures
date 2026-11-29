import FairPairedQuaternionFamilyCore

namespace GillibertFairTraversal.QuaternionRoute
open PairedPrimeRouting CyclicLift
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

def cut {d : Nat} [NeZero d] (label : Fin d → Fin 48 → Fin 3) (start : Fin d → Fin 48) (r : Fin d) :=
  label r (fmod 48 (47+(start r).val) (by decide))
def indicator (x c : Fin 3) : Nat := if x=c then 1 else 0
def cutSum {d : Nat} [NeZero d] (_hd : 0<d) (label : Fin d → Fin 48 → Fin 3)
    (start : Fin d → Fin 48) (n : Nat) (c : Fin 3) :=
  ((List.range n).map fun r => indicator (cut label start (Fin.ofNat d r)) c).sum
def joinSum {d : Nat} [NeZero d] (join : Fin d → Fin 3) (n : Nat) (c : Fin 3) :=
  ((List.range n).map fun r => indicator (join (Fin.ofNat d r)) c).sum

def atLetter {d : Nat} [NeZero d] (L : Nat) (label : Fin d → Fin 48 → Fin 3)
    (start : Fin d → Fin 48) (join : Fin d → Fin 3) (r t : Nat) : Fin 3 :=
  if t+1<L*48 then label (Fin.ofNat d r) (fmod 48 (t+(start (Fin.ofNat d r)).val) (by decide))
  else join (Fin.ofNat d r)
def fullPrefix {d : Nat} [NeZero d] (L : Nat) (label : Fin d → Fin 48 → Fin 3)
    (start : Fin d → Fin 48) (join : Fin d → Fin 3) (n : Nat) : List (Fin 3) :=
  (List.range (n*(L*48))).map fun i => atLetter L label start join (i/(L*48)) (i%(L*48))
def rowWord {d : Nat} [NeZero d] (L : Nat) (label : Fin d → Fin 48 → Fin 3)
    (start : Fin d → Fin 48) (join : Fin d → Fin 3) (r : Nat) :=
  (List.range (L*48)).map (atLetter L label start join r)
def pathWord {d : Nat} [NeZero d] (L : Nat) (label : Fin d → Fin 48 → Fin 3)
    (start : Fin d → Fin 48) (join : Fin d → Fin 3) : List (Fin 3) :=
  (List.range (d*(L*48)-1)).map fun i => atLetter L label start join (i/(L*48)) (i%(L*48))

theorem fullPrefix_succ {d : Nat} [NeZero d] (L : Nat) (hL : 0<L)
    (label : Fin d → Fin 48 → Fin 3) (start : Fin d → Fin 48) (join : Fin d → Fin 3) (n : Nat) :
    fullPrefix L label start join (n+1)=fullPrefix L label start join n++rowWord L label start join n := by
  unfold fullPrefix rowWord
  rw [Nat.succ_mul,List.range_add,List.map_append,List.map_map]
  congr 1
  apply List.map_congr_left
  intro t ht
  have h := List.mem_range.mp ht
  dsimp only [Function.comp_def]
  have div : (n*(L*48)+t)/(L*48)=n := by
    rw [Nat.mul_comm n (L*48),Nat.mul_add_div (by omega),Nat.div_eq_of_lt h,Nat.add_zero]
  have mod : (n*(L*48)+t)%(L*48)=t := by
    rw [Nat.add_mod,Nat.mul_mod_left,Nat.zero_add,Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt h]
  rw [div,mod]

def periodic {d : Nat} [NeZero d] (L : Nat) (label : Fin d → Fin 48 → Fin 3) (r : Fin d) (a : Fin 48) :=
  (List.range (L*48)).map fun t => label r (fmod 48 (t+a.val) (by decide))

theorem periodic_count {d : Nat} [NeZero d] (label : Fin d → Fin 48 → Fin 3) (baseCount : Fin 3 → Nat)
    (cert : ∀ r a c,(periodic 1 label r a).count c=baseCount c)
    (L : Nat) (r : Fin d) (a : Fin 48) (c : Fin 3) :
    (periodic L label r a).count c=L*baseCount c := by
  have next (n : Nat) : periodic (n+1) label r a=periodic n label r a++periodic 1 label r a := by
    unfold periodic
    rw [Nat.succ_mul,List.range_add,List.map_append,List.map_map]
    congr 1
    apply List.map_congr_left
    intro t _
    apply congrArg (label r)
    apply Fin.ext
    change (n*48+t+a.val)%48=(t+a.val)%48
    omega
  induction L with
  | zero => simp [periodic]
  | succ n ih => rw [next,List.count_append,ih,cert,Nat.succ_mul]

theorem row_count {d : Nat} [NeZero d] (L : Nat) (hL : 0<L) (label : Fin d → Fin 48 → Fin 3)
    (start : Fin d → Fin 48) (join : Fin d → Fin 3) (baseCount : Fin 3 → Nat)
    (cert : ∀ r a c,(periodic 1 label r a).count c=baseCount c) (r : Nat) (c : Fin 3) :
    (rowWord L label start join r).count c+indicator (cut label start (Fin.ofNat d r)) c=
      L*baseCount c+indicator (join (Fin.ofNat d r)) c := by
  let a := start (Fin.ofNat d r)
  let arc := (List.range (L*48-1)).map fun t => label (Fin.ofNat d r) (fmod 48 (t+a.val) (by decide))
  have hi : fmod 48 (L*48-1+a.val) (by decide)=fmod 48 (47+a.val) (by decide) := Fin.ext (by
    change (L*48-1+a.val)%48=(47+a.val)%48
    omega)
  have closed : periodic L label (Fin.ofNat d r) a=arc++[cut label start (Fin.ofNat d r)] := by
    unfold periodic arc cut
    conv => lhs; rw [show L*48=(L*48-1)+1 by omega,List.range_succ,List.map_append]
    simp only [List.map_cons,List.map_nil,hi]
    rfl
  have opened : rowWord L label start join r=arc++[join (Fin.ofNat d r)] := by
    unfold rowWord
    conv => lhs; rw [show L*48=(L*48-1)+1 by omega,List.range_succ,List.map_append]
    have inner : ∀ t ∈ List.range (L*48-1),atLetter L label start join r t=
        label (Fin.ofNat d r) (fmod 48 (t+a.val) (by decide)) := by
      intro t ht
      have := List.mem_range.mp ht
      simp only [atLetter,if_pos (by omega : t+1<L*48)]
      rfl
    rw [List.map_congr_left inner]
    simp only [List.map_cons,List.map_nil,atLetter,show ¬(L*48-1+1<L*48) by omega,if_false]
    rfl
  have h := periodic_count label baseCount cert L (Fin.ofNat d r) a c
  rw [closed,List.count_append] at h
  rw [opened,List.count_append]
  simp only [List.count_cons,List.count_nil,beq_iff_eq,indicator] at h ⊢
  omega

theorem full_count {d : Nat} [NeZero d] (hd : 0<d) (L : Nat) (hL : 0<L) (label : Fin d → Fin 48 → Fin 3)
    (start : Fin d → Fin 48) (join : Fin d → Fin 3) (baseCount : Fin 3 → Nat)
    (cert : ∀ r a c,(periodic 1 label r a).count c=baseCount c) (n : Nat) (c : Fin 3) :
    (fullPrefix L label start join n).count c+cutSum hd label start n c=
      n*(L*baseCount c)+joinSum join n c := by
  induction n with
  | zero => simp [fullPrefix,cutSum,joinSum]
  | succ n ih =>
    have row := row_count L hL label start join baseCount cert n c
    rw [fullPrefix_succ L hL,List.count_append]
    simp only [cutSum,joinSum,List.range_succ,List.map_append,List.sum_append,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.succ_mul] at ih ⊢
    omega

theorem path_count {d : Nat} [NeZero d] (hd : 0<d) (L : Nat) (hL : 0<L) (label : Fin d → Fin 48 → Fin 3)
    (start : Fin d → Fin 48) (join : Fin d → Fin 3) (baseCount : Fin 3 → Nat)
    (cert : ∀ r a c,(periodic 1 label r a).count c=baseCount c) (c : Fin 3) :
    (pathWord L label start join).count c+cutSum hd label start d c=
      (d*L)*baseCount c+joinSum join (d-1) c := by
  have hn : 0<L*48 := by omega
  have endEq : d*(L*48)=(d-1)*(L*48)+(L*48) := by
    have e : d=(d-1)+1 := by omega
    conv => lhs; rw [e,Nat.add_mul,Nat.one_mul]
  have div : (d*(L*48)-1)/(L*48)=d-1 := by
    have e : d*(L*48)-1=(L*48)*(d-1)+(L*48-1) := by rw [Nat.mul_comm (L*48) (d-1)]; omega
    rw [e,Nat.mul_add_div hn,Nat.div_eq_of_lt (by omega),Nat.add_zero]
  have mod : (d*(L*48)-1)%(L*48)=L*48-1 := by
    have e : d*(L*48)-1=(d-1)*(L*48)+(L*48-1) := by omega
    have hrem : L*48-1<L*48 := by omega
    rw [e,Nat.add_mod,Nat.mul_mod_left,Nat.zero_add,Nat.mod_eq_of_lt hrem,Nat.mod_eq_of_lt hrem]
  have split : fullPrefix L label start join d=pathWord L label start join++[join (Fin.ofNat d (d-1))] := by
    unfold fullPrefix pathWord
    conv => lhs; rw [show d*(L*48)=(d*(L*48)-1)+1 by omega,List.range_succ,List.map_append]
    simp only [List.map_cons,List.map_nil,div,mod,atLetter,show ¬(L*48-1+1<L*48) by omega,if_false]
  have h := full_count hd L hL label start join baseCount cert d c
  rw [split,List.count_append] at h
  have js : joinSum join d c=joinSum join (d-1) c+indicator (join (Fin.ofNat d (d-1))) c := by
    have ranges : List.range d=List.range (d-1)++[d-1] := by
      conv => lhs; rw [show d=(d-1)+1 by omega,List.range_succ]
    unfold joinSum
    rw [ranges,List.map_append,List.sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
  rw [js] at h
  simp only [List.count_cons,List.count_nil,beq_iff_eq,indicator] at h
  rw [Nat.mul_assoc]
  omega

#print axioms fullPrefix_succ
#print axioms periodic_count
#print axioms row_count
#print axioms path_count
end GillibertFairTraversal.QuaternionRoute
