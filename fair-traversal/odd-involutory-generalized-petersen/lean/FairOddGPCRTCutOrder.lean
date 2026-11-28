import FairOddGPCRTCycles

/-! SOURCE ONLY. Actual bijections for reversing a cycle after cutting
its first edge, with exact endpoints. Consecutive adjacency of the cut
order is a separate next obligation; no Hamiltonian path is assumed. -/
namespace GillibertFairTraversal.OddGPCRT

def cutIndexFun (N : ℕ) (hN : 0 < N) (i : Fin N) : Fin N :=
  if hi : i.val=0 then ⟨0,hN⟩ else ⟨N-i.val,by have := i.isLt; omega⟩

theorem cutIndexFun_involutive (N : ℕ) (hN : 0 < N) :
    Function.Involutive (cutIndexFun N hN) := by
  intro i
  apply Fin.ext
  by_cases hi : i.val=0
  · simp [cutIndexFun,hi]
  · have hz : N-i.val≠0 := by have := i.isLt; omega
    simp [cutIndexFun,hi,hz]
    omega

def cutIndex (N : ℕ) (hN : 0 < N) : Fin N ≃ Fin N where
  toFun := cutIndexFun N hN
  invFun := cutIndexFun N hN
  left_inv := cutIndexFun_involutive N hN
  right_inv := cutIndexFun_involutive N hN

theorem cutIndex_zero (N : ℕ) (hN : 0 < N) :
    cutIndex N hN ⟨0,hN⟩=⟨0,hN⟩ := by
  apply Fin.ext
  change (cutIndexFun N hN ⟨0,hN⟩).val=0
  simp [cutIndexFun]

theorem cutIndex_last (N : ℕ) (hN : 2 ≤ N) :
    cutIndex N (by omega) ⟨N-1,by omega⟩=⟨1,by omega⟩ := by
  apply Fin.ext
  have hz : N-1≠0 := by omega
  change (cutIndexFun N (by omega) ⟨N-1,by omega⟩).val=1
  simp only [cutIndexFun,dif_neg hz]
  omega

def cutCycleOrder {W : Type*} {N : ℕ} (hN : 0 < N) (e : Fin N ≃ W) : Fin N ≃ W :=
  (cutIndex N hN).trans e

theorem cutCycleOrder_first {W : Type*} {N : ℕ} (hN : 0 < N) (e : Fin N ≃ W) :
    cutCycleOrder hN e ⟨0,hN⟩=e ⟨0,hN⟩ := by
  simp only [cutCycleOrder,Equiv.trans_apply,cutIndex_zero]

theorem cutCycleOrder_last {W : Type*} {N : ℕ} (hN : 2 ≤ N) (e : Fin N ≃ W) :
    cutCycleOrder (by omega) e ⟨N-1,by omega⟩=e ⟨1,by omega⟩ := by
  simp only [cutCycleOrder,Equiv.trans_apply,cutIndex_last N hN]

def pairCutOrder (r s : ℕ) (hr : 3 ≤ r) (hs0 : 0 < s) (hs : Odd s)
    (a : ZMod r) (c : ZMod s) :
    Fin (s*4) ≃ Band r s (fun x => x=a ∨ x=a+1) :=
  cutCycleOrder (by omega) (pairCycleOrder r s hr hs0 hs a c)

def tripleCutOrder (r s : ℕ) (hr : 3 ≤ r) (hs0 : 0 < s) (hs : Odd s)
    (c : ZMod s) :
    Fin (s*6) ≃ Band r s (fun x => x=0 ∨ x=1 ∨ x=-1) :=
  cutCycleOrder (by omega) (tripleCycleOrder r s hr hs0 hs c)

theorem pairCutOrder_first (r s : ℕ) (hr : 3 ≤ r) (hs0 : 0 < s) (hs : Odd s)
    (a : ZMod r) (c : ZMod s) :
    (pairCutOrder r s hr hs0 hs a c ⟨0,by omega⟩).val=(false,(a,c)) := by
  rw [show pairCutOrder r s hr hs0 hs a c ⟨0,by omega⟩=
      pairCycleOrder r s hr hs0 hs a c ⟨0,by omega⟩ from cutCycleOrder_first _ _]
  have hi : finProdFinEquiv ((⟨0,hs0⟩ : Fin s),(0 : Fin 4))=
      (⟨0,by omega⟩ : Fin (s*4)) := by
    apply Fin.ext
    change (0 : Fin 4).val+4*0=0
    norm_num
  have h := pairCycleOrder_apply r s hr hs0 hs a c ⟨0,hs0⟩ (0 : Fin 4)
  rw [hi] at h
  simpa [pairCycleVertex,pairSegment] using h

theorem pairCutOrder_last (r s : ℕ) (hr : 3 ≤ r) (hs0 : 0 < s) (hs : Odd s)
    (a : ZMod r) (c : ZMod s) :
    (pairCutOrder r s hr hs0 hs a c ⟨s*4-1,by omega⟩).val=(false,(a+1,c+1)) := by
  rw [show pairCutOrder r s hr hs0 hs a c ⟨s*4-1,by omega⟩=
      pairCycleOrder r s hr hs0 hs a c ⟨1,by omega⟩ from cutCycleOrder_last (by omega) _]
  have hi : finProdFinEquiv ((⟨0,hs0⟩ : Fin s),(1 : Fin 4))=
      (⟨1,by omega⟩ : Fin (s*4)) := by
    apply Fin.ext
    change (1 : Fin 4).val+4*0=1
    norm_num
  have h := pairCycleOrder_apply r s hr hs0 hs a c ⟨0,hs0⟩ (1 : Fin 4)
  rw [hi] at h
  simpa [pairCycleVertex,pairSegment] using h

theorem tripleCutOrder_first (r s : ℕ) (hr : 3 ≤ r) (hs0 : 0 < s) (hs : Odd s)
    (c : ZMod s) :
    (tripleCutOrder r s hr hs0 hs c ⟨0,by omega⟩).val=(false,(0,c)) := by
  rw [show tripleCutOrder r s hr hs0 hs c ⟨0,by omega⟩=
      tripleCycleOrder r s hr hs0 hs c ⟨0,by omega⟩ from cutCycleOrder_first _ _]
  have hi : finProdFinEquiv ((⟨0,hs0⟩ : Fin s),(0 : Fin 6))=
      (⟨0,by omega⟩ : Fin (s*6)) := by
    apply Fin.ext
    change (0 : Fin 6).val+6*0=0
    norm_num
  have h := tripleCycleOrder_apply r s hr hs0 hs c ⟨0,hs0⟩ (0 : Fin 6)
  rw [hi] at h
  simpa [tripleCycleVertex,tripleSegment] using h

theorem tripleCutOrder_last (r s : ℕ) (hr : 3 ≤ r) (hs0 : 0 < s) (hs : Odd s)
    (c : ZMod s) :
    (tripleCutOrder r s hr hs0 hs c ⟨s*6-1,by omega⟩).val=(false,(1,c+1)) := by
  rw [show tripleCutOrder r s hr hs0 hs c ⟨s*6-1,by omega⟩=
      tripleCycleOrder r s hr hs0 hs c ⟨1,by omega⟩ from cutCycleOrder_last (by omega) _]
  have hi : finProdFinEquiv ((⟨0,hs0⟩ : Fin s),(1 : Fin 6))=
      (⟨1,by omega⟩ : Fin (s*6)) := by
    apply Fin.ext
    change (1 : Fin 6).val+6*0=1
    norm_num
  have h := tripleCycleOrder_apply r s hr hs0 hs c ⟨0,hs0⟩ (1 : Fin 6)
  rw [hi] at h
  simpa [tripleCycleVertex,tripleSegment] using h

#print axioms cutIndexFun_involutive
#print axioms cutCycleOrder_first
#print axioms cutCycleOrder_last
#print axioms pairCutOrder_first
#print axioms pairCutOrder_last
#print axioms tripleCutOrder_first
#print axioms tripleCutOrder_last
end GillibertFairTraversal.OddGPCRT
