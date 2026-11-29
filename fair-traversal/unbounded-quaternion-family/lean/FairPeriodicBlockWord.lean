import FairFiniteBlockWord
import FairCyclicCoverLift

namespace GillibertFairTraversal.PeriodicBlockWord
open CyclicLift

def full {C : Type} (label : Fin 48 → C) (a : Fin 48) (L : Nat) : List C :=
  (List.range (L*48)).map fun t => label (fmod 48 (t+a.val) (by decide))

def arc {C : Type} (label : Fin 48 → C) (a : Fin 48) (L : Nat) : List C :=
  (List.range (L*48-1)).map fun t => label (fmod 48 (t+a.val) (by decide))

theorem full_count {C : Type} [DecidableEq C] (label : Fin 48 → C) (c : C) (A : Nat)
    (base : ∀ a,(full label a 1).count c=A) (a : Fin 48) (L : Nat) :
    (full label a L).count c=L*A := by
  have next (n : Nat) : full label a (n+1)=full label a n++full label a 1 := by
    unfold full
    rw [Nat.succ_mul,List.range_add,List.map_append,List.map_map]
    congr 1
    apply List.map_congr_left
    intro t _
    apply congrArg label
    apply Fin.ext
    change (n*48+t+a.val)%48=(t+a.val)%48
    omega
  induction L with
  | zero => simp [full]
  | succ n ih => rw [next,List.count_append,ih,base,Nat.succ_mul]

theorem arc_count {C : Type} [DecidableEq C] (label : Fin 48 → C) (a : Fin 48)
    (L : Nat) (hL : 0<L) (c cut : C) (A : Nat)
    (base : ∀ a,(full label a 1).count c=A)
    (last : label (fmod 48 (47+a.val) (by decide))=cut) :
    (arc label a L).count c+(if cut=c then 1 else 0)=L*A := by
  have hm : fmod 48 (L*48-1+a.val) (by decide)=fmod 48 (47+a.val) (by decide) := by
    apply Fin.ext
    change (L*48-1+a.val)%48=(47+a.val)%48
    omega
  have hs : full label a L=arc label a L++[cut] := by
    unfold full arc
    conv => lhs; rw [show L*48=(L*48-1)+1 by omega,List.range_succ,List.map_append]
    simp only [List.map_cons,List.map_nil,hm,last]
  have hh := full_count label c A base a L
  rw [hs,List.count_append] at hh
  by_cases h : cut=c <;> simpa [h] using hh

theorem arc_length {C : Type} (label : Fin 48 → C) (a : Fin 48) (L : Nat) :
    (arc label a L).length=L*48-1 := by simp only [arc,List.length_map,List.length_range]

theorem arc_get {C : Type} (label : Fin 48 → C) (a : Fin 48) (L t : Nat) (ht : t+1<L*48) :
    (arc label a L)[t]?=some (label (fmod 48 (t+a.val) (by decide))) := by
  rw [arc,List.getElem?_map,List.getElem?_range (show t<L*48-1 by omega)]
  rfl

def word {d : Nat} (hd : 0<d) (label : Fin d → Fin 48 → Fin 3)
    (port : Fin d → Fin 48) (join : Fin d → Fin 3) (L : Nat) : List (Fin 3) :=
  FiniteBlockWord.chain (fun n => arc (label (fmod d n hd)) (port (fmod d n hd)) L)
    (fun n => join (fmod d n hd)) (d-1)

theorem word_length {d : Nat} (hd : 0<d) (label : Fin d → Fin 48 → Fin 3)
    (port : Fin d → Fin 48) (join : Fin d → Fin 3) (L : Nat) (hL : 0<L) :
    (word hd label port join L).length=d*(L*48)-1 := by
  rw [word,FiniteBlockWord.chain_length _ _ (L*48) (by omega) (fun _ => arc_length _ _ _),
    show d-1+1=d by omega]

theorem word_get_row {d : Nat} (hd : 0<d) (label : Fin d → Fin 48 → Fin 3)
    (port : Fin d → Fin 48) (join : Fin d → Fin 3) (L : Nat) (hL : 0<L)
    (r : Fin d) (t : Nat) (ht : t+1<L*48) :
    (word hd label port join L)[r.val*(L*48)+t]?=
      some (label r (fmod 48 (t+(port r).val) (by decide))) := by
  have hf : fmod d r.val hd=r := Fin.ext (Nat.mod_eq_of_lt r.isLt)
  rw [word,FiniteBlockWord.chain_get_row _ _ (L*48) (by omega) (fun _ => arc_length _ _ _)
    (d-1) r.val t (by have := r.isLt; omega) ht]
  rw [hf]
  exact arc_get (label r) (port r) L t ht

theorem word_get_bridge {d : Nat} (hd : 0<d) (label : Fin d → Fin 48 → Fin 3)
    (port : Fin d → Fin 48) (join : Fin d → Fin 3) (L : Nat) (hL : 0<L)
    (r : Fin d) (hr : r.val+1<d) :
    (word hd label port join L)[r.val*(L*48)+(L*48-1)]?=some (join r) := by
  have hf : fmod d r.val hd=r := Fin.ext (Nat.mod_eq_of_lt r.isLt)
  rw [word,FiniteBlockWord.chain_get_bridge _ _ (L*48) (by omega) (fun _ => arc_length _ _ _)
    (d-1) r.val (by omega),hf]

theorem word_count {d : Nat} (hd : 0<d) (label : Fin d → Fin 48 → Fin 3)
    (port : Fin d → Fin 48) (join cut : Fin d → Fin 3) (L : Nat) (hL : 0<L)
    (c : Fin 3) (A : Nat)
    (base : ∀ r a,(full (label r) a 1).count c=A)
    (last : ∀ r,label r (fmod 48 (47+(port r).val) (by decide))=cut r) :
    (word hd label port join L).count c+
      ((List.range d).map (fun n => cut (fmod d n hd))).count c=
      d*(L*A)+((List.range (d-1)).map (fun n => join (fmod d n hd))).count c := by
  have hh := FiniteBlockWord.chain_count_cut
    (fun n => arc (label (fmod d n hd)) (port (fmod d n hd)) L)
    (fun n => join (fmod d n hd)) (fun n => cut (fmod d n hd)) (L*A) c
    (fun n => arc_count _ _ L hL c _ A (base _) (last _)) (d-1)
  simpa only [word,show d-1+1=d by omega] using hh

#print axioms word_count
#print axioms word_get_row
#print axioms word_get_bridge
end GillibertFairTraversal.PeriodicBlockWord
