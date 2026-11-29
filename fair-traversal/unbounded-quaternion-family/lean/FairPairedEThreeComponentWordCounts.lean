import FairPairedEThreeComponentData

namespace GillibertFairTraversal.PairedPhysicalLift.EThreeComponent
open PairedPrimeRouting CyclicLift

def shiftedRowWord (L : Nat) (i : Fin 3) (a : Fin 48) : List Nat :=
  (List.range (L*48)).map fun t => (rowLetter i (fmod 48 (t+a.val) (by decide))).val

def arcWord (L : Nat) (i : Fin 3) : List Nat :=
  (List.range (L*48-1)).map fun t => (rowLetter i (fmod 48 (t+(port i).val) (by decide))).val

def pathWord (L : Nat) : List Nat :=
  arcWord L 0 ++ [2] ++ arcWord L 1 ++ [2] ++ arcWord L 2

theorem shifted_row_count (L : Nat) (i : Fin 3) (a : Fin 48) (c : Fin 3) :
    (shiftedRowWord L i a).count c.val=L*(digits E).count c.val := by
  have base : ∀ (i : Fin 3) (a : Fin 48) (c : Fin 3),
      (shiftedRowWord 1 i a).count c.val=(digits E).count c.val := by decide
  have next (n : Nat) : shiftedRowWord (n+1) i a=shiftedRowWord n i a++shiftedRowWord 1 i a := by
    unfold shiftedRowWord
    rw [Nat.succ_mul,List.range_add,List.map_append,List.map_map]
    congr 1
    apply List.map_congr_left
    intro t _
    apply congrArg (fun z => (rowLetter i z).val)
    apply Fin.ext
    change (n*48+t+a.val)%48=(t+a.val)%48
    omega
  induction L with
  | zero => simp [shiftedRowWord]
  | succ n ih => rw [next,List.count_append,ih,base,Nat.succ_mul]

theorem arc_count (L : Nat) (hL : 0<L) (i : Fin 3) (c : Fin 3) :
    (arcWord L i).count c.val+(if (cutColour i).val=c.val then 1 else 0)=
      L*(digits E).count c.val := by
  have hm : fmod 48 (L*48-1+(port i).val) (by decide)=
      fmod 48 (47+(port i).val) (by decide) := by
    apply Fin.ext
    change (L*48-1+(port i).val)%48=(47+(port i).val)%48
    omega
  have hc : ∀ i : Fin 3,rowLetter i (fmod 48 (47+(port i).val) (by decide))=cutColour i := by decide
  have split : shiftedRowWord L i (port i)=arcWord L i++[(cutColour i).val] := by
    unfold shiftedRowWord arcWord
    conv => lhs; rw [show L*48=(L*48-1)+1 by omega,List.range_succ,List.map_append]
    simp only [List.map_cons,List.map_nil,hm,hc]
  have hh := shifted_row_count L i (port i) c
  rw [split,List.count_append] at hh
  by_cases h : (cutColour i).val=c.val <;> simpa [h] using hh

theorem path_word_profile (L : Nat) (hL : 0<L) :
    profile (pathWord L)=[42*L-1,54*L-2,48*L+2] := by
  have h00 := arc_count L hL 0 0
  have h01 := arc_count L hL 0 1
  have h02 := arc_count L hL 0 2
  have h10 := arc_count L hL 1 0
  have h11 := arc_count L hL 1 1
  have h12 := arc_count L hL 1 2
  have h20 := arc_count L hL 2 0
  have h21 := arc_count L hL 2 1
  have h22 := arc_count L hL 2 2
  change (arcWord L 0).count 0+1=L*14 at h00
  change (arcWord L 0).count 1+0=L*18 at h01
  change (arcWord L 0).count 2+0=L*16 at h02
  change (arcWord L 1).count 0+0=L*14 at h10
  change (arcWord L 1).count 1+1=L*18 at h11
  change (arcWord L 1).count 2+0=L*16 at h12
  change (arcWord L 2).count 0+0=L*14 at h20
  change (arcWord L 2).count 1+1=L*18 at h21
  change (arcWord L 2).count 2+0=L*16 at h22
  simp only [profile,pathWord,List.count_append,List.count_cons,List.count_nil]
  simp only [List.cons.injEq,and_true]
  change (_+0+_+0+_=42*L-1) ∧ (_+0+_+0+_=54*L-2) ∧ (_+1+_+1+_=48*L+2)
  exact ⟨by omega,by omega,by omega⟩

theorem arc_word_length (L : Nat) (i : Fin 3) : (arcWord L i).length=L*48-1 := by
  simp only [arcWord,List.length_map,List.length_range]

theorem path_word_length (L : Nat) (hL : 0<L) : (pathWord L).length=3*(L*48)-1 := by
  simp only [pathWord,List.length_append,arc_word_length,List.length_cons,List.length_nil]
  omega

#print axioms shifted_row_count
#print axioms arc_count
#print axioms path_word_profile
#print axioms path_word_length
end GillibertFairTraversal.PairedPhysicalLift.EThreeComponent
