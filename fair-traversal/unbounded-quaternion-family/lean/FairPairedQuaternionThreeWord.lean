import FairPairedQuaternionThreeData

namespace GillibertFairTraversal.PairedPhysicalLift.QuaternionThree
open PairedPrimeRouting CyclicLift
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

def cutColour (k r : Fin 3) : Fin 3 := if k=2 then r else Fin.ofNat 3 (2-r.val)
def fullWord (L : Nat) (b : Bool) (a : Fin 48) : List Nat :=
  (List.range (L*48)).map fun t =>
    let i := fmod 48 (t+a.val) (by decide)
    (letter48 tour (if b then (next48 i).rev else i)).val
def arcWord (L : Nat) (k r : Fin 3) : List Nat :=
  (List.range (L*48-1)).map fun t =>
    (cycleLetter k r (fmod 48 (t+(entryIndex k r).val) (by decide))).val
def pathWord (L : Nat) (k : Fin 3) : List Nat :=
  arcWord L k 0++[(bridge k 0).val]++arcWord L k 1++[(bridge k 1).val]++arcWord L k 2

theorem full_count (L : Nat) (b : Bool) (a : Fin 48) (c : Fin 3) :
    (fullWord L b a).count c.val=L*(digits tour).count c.val := by
  have base : ∀ (b : Bool) (a : Fin 48) (c : Fin 3),
      (fullWord 1 b a).count c.val=(digits tour).count c.val := by decide
  have next (n : Nat) : fullWord (n+1) b a=fullWord n b a++fullWord 1 b a := by
    unfold fullWord
    rw [Nat.succ_mul,List.range_add,List.map_append,List.map_map]
    congr 1
    apply List.map_congr_left
    intro t _
    have he : fmod 48 (n*48+t+a.val) (by decide)=fmod 48 (t+a.val) (by decide) := Fin.ext (by
      change (n*48+t+a.val)%48=(t+a.val)%48
      omega)
    dsimp only [Function.comp_def]
    rw [he]
  induction L with
  | zero => simp [fullWord]
  | succ n ih => rw [next,List.count_append,ih,base,Nat.succ_mul]

theorem arc_count (L : Nat) (hL : 0<L) (k r : Fin 3) (c : Fin 3) :
    (arcWord L k r).count c.val+(if (cutColour k r).val=c.val then 1 else 0)=
      L*(digits tour).count c.val := by
  have hm : fmod 48 (L*48-1+(entryIndex k r).val) (by decide)=
      fmod 48 (47+(entryIndex k r).val) (by decide) := Fin.ext (by
    change (L*48-1+(entryIndex k r).val)%48=(47+(entryIndex k r).val)%48
    omega)
  have hc : ∀ k r : Fin 3,cycleLetter k r (fmod 48 (47+(entryIndex k r).val) (by decide))=cutColour k r := by decide
  have split : fullWord L (backward k r) (entryIndex k r)=arcWord L k r++[(cutColour k r).val] := by
    unfold fullWord arcWord
    conv => lhs; rw [show L*48=(L*48-1)+1 by omega,List.range_succ,List.map_append]
    simp only [List.map_cons,List.map_nil,hm,cycleLetter] at hc ⊢
    rw [hc]
  have hh := full_count L (backward k r) (entryIndex k r) c
  rw [split,List.count_append] at hh
  by_cases h : (cutColour k r).val=c.val <;> simpa [h] using hh

theorem path_profile (L : Nat) (hL : 0<L) (k : Fin 3) :
    profile (pathWord L k)=[45*L,45*L-1,54*L] := by
  have h00 := arc_count L hL k 0 0
  have h01 := arc_count L hL k 0 1
  have h02 := arc_count L hL k 0 2
  have h10 := arc_count L hL k 1 0
  have h11 := arc_count L hL k 1 1
  have h12 := arc_count L hL k 1 2
  have h20 := arc_count L hL k 2 0
  have h21 := arc_count L hL k 2 1
  have h22 := arc_count L hL k 2 2
  have cases3 : k=0 ∨ k=1 ∨ k=2 := by
    rcases (show k.val=0 ∨ k.val=1 ∨ k.val=2 by omega) with h|h|h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  rcases cases3 with rfl|rfl|rfl
  all_goals
    simp only [cutColour] at h00 h01 h02 h10 h11 h12 h20 h21 h22
    simp only [profile,pathWord,List.count_append,List.count_cons,List.count_nil,List.cons.injEq,and_true]
    change ( _=45*L) ∧ (_=45*L-1) ∧ (_=54*L)
    change _+_=L*15 at h00 h01 h10 h11 h20 h21
    change _+_=L*18 at h02 h12 h22
    simp [bridge] at h00 h01 h02 h10 h11 h12 h20 h21 h22 ⊢
    exact ⟨by omega,by omega,by omega⟩

theorem arc_length (L : Nat) (k r : Fin 3) : (arcWord L k r).length=L*48-1 := by
  simp only [arcWord,List.length_map,List.length_range]
theorem path_length (L : Nat) (hL : 0<L) (k : Fin 3) : (pathWord L k).length=3*(L*48)-1 := by
  simp only [pathWord,List.length_append,arc_length,List.length_cons,List.length_nil]
  omega

#print axioms full_count
#print axioms arc_count
#print axioms path_profile
end GillibertFairTraversal.PairedPhysicalLift.QuaternionThree
