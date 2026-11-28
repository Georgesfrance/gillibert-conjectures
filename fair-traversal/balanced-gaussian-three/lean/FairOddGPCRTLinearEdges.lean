import FairOddGPCRTCycleEdges
import FairOddGPCRTCutOrder
import FairCyclicVoltageEnumerationWalk
import FairCyclicVoltageIndexStep

/-! New source: derive actual linear edges after each cut from the
proved cyclic-coordinate edges, before any global Hamiltonian assembly.
The five foundation modules remain unchanged. -/
namespace GillibertFairTraversal.OddGPCRT
open SimpleGraph
open CyclicVoltage

def phaseIndex (s d : ℕ) (hs : 0 < s) : Fin (s*d) ≃ ZMod s × Fin d := by
  have : NeZero s := ⟨by omega⟩
  exact (finProdFinEquiv.symm : Fin (s*d) ≃ Fin s × Fin d).trans
    (Equiv.prodCongr (ZMod.finEquiv s).toEquiv (Equiv.refl _))

theorem phaseIndex_apply (s d : ℕ) (hs : 0 < s) (i : Fin s) (j : Fin d) :
    phaseIndex s d hs (finProdFinEquiv (i,j))=((i.val : ZMod s),j) := by
  have : NeZero s := ⟨by omega⟩
  simp only [phaseIndex,Equiv.trans_apply,Equiv.symm_apply_apply]
  change (ZMod.finEquiv s i,j)=_
  rw [residue_fin_eq_natCast]

theorem phaseIndex_formula (s d : ℕ) (hs : 0 < s) (hd : 0 < d) (k : Fin (s*d)) :
    phaseIndex s d hs k=(((k.val/d : ℕ) : ZMod s),⟨k.val%d,Nat.mod_lt _ hd⟩) := by
  let i : Fin s := ⟨k.val/d,quotient_lt_of_index_lt k.val s d hd k.isLt⟩
  let j : Fin d := ⟨k.val%d,Nat.mod_lt _ hd⟩
  have hidx : finProdFinEquiv (i,j)=k := by
    apply Fin.ext
    exact Nat.mod_add_div k.val d
  have h := phaseIndex_apply s d hs i j
  rw [hidx] at h
  exact h

theorem phaseIndex_consecutive (s d : ℕ) (hs : 0 < s) (hd : 2 ≤ d)
    (k : ℕ) (hk : k+1 < s*d) :
    phaseIndex s d hs ⟨k+1,hk⟩=
      cycleNext (by omega) (phaseIndex s d hs ⟨k,by omega⟩) := by
  rw [phaseIndex_formula s d hs (by omega),phaseIndex_formula s d hs (by omega)]
  rcases successor_quotient_remainder k d hd with
    ⟨hinside,hdiv,hrem⟩ | ⟨hlast,hdiv,hrem⟩
  · simp only [cycleNext,dif_pos hinside,hdiv,hrem]
  · have hnot : ¬(k%d+1<d) := by omega
    simp only [cycleNext,dif_neg hnot,hdiv,hrem,Nat.cast_add,Nat.cast_one]

theorem phaseIndex_wrap (s d : ℕ) (hs : 0 < s) (hd : 2 ≤ d) :
    cycleNext (by omega) (phaseIndex s d hs ⟨s*d-1,by
      have := Nat.mul_pos hs (show 0 < d by omega)
      omega⟩)=
      phaseIndex s d hs ⟨0,Nat.mul_pos hs (by omega)⟩ := by
  have hN : 0 < s*d := Nat.mul_pos hs (by omega)
  let k := s*d-1
  have hkp : k+1=s*d := by dsimp [k]; omega
  have hq : k/d < s := quotient_lt_of_index_lt k s d (by omega) (by dsimp [k]; omega)
  have hdv : (k+1)/d=s := by rw [hkp,Nat.mul_comm s d,Nat.mul_div_right _ (by omega)]
  obtain ⟨hlast,hdiv,hrem⟩ : k%d+1=d ∧ (k+1)/d=k/d+1 ∧ (k+1)%d=0 := by
    rcases successor_quotient_remainder k d hd with h | h
    · have := h.2.1
      omega
    · exact h
  have hqs : k/d+1=s := by omega
  have hz : ((k/d : ℕ) : ZMod s)+1=0 := by
    have h := congrArg (fun n : ℕ => (n : ZMod s)) hqs
    simpa only [Nat.cast_add,Nat.cast_one,ZMod.natCast_self] using h
  rw [phaseIndex_formula s d hs (by omega),phaseIndex_formula s d hs (by omega)]
  change cycleNext (by omega) (((k/d : ℕ) : ZMod s),⟨k%d,by omega⟩)=_
  simp only [cycleNext,dif_neg (show ¬(k%d+1<d) by omega),hz,
    Nat.zero_div,Nat.zero_mod,Nat.cast_zero]

theorem pairCycleOrder_consecutive (r s : ℕ) (hr : 3 ≤ r) (hs0 : 0 < s) (hs : Odd s)
    (a : ZMod r) (c : ZMod s) (k : ℕ) (hk : k+1 < s*4) :
    (graph r s).Adj (pairCycleOrder r s hr hs0 hs a c ⟨k,by omega⟩).val
      (pairCycleOrder r s hr hs0 hs a c ⟨k+1,hk⟩).val := by
  change (graph r s).Adj
    (pairCycleEquiv r s hr hs a c (phaseIndex s 4 hs0 ⟨k,by omega⟩)).val
    (pairCycleEquiv r s hr hs a c (phaseIndex s 4 hs0 ⟨k+1,hk⟩)).val
  rw [phaseIndex_consecutive s 4 hs0 (by decide) k hk]
  exact pairCycleEquiv_next_adj r s hr hs a c _ _

theorem tripleCycleOrder_consecutive (r s : ℕ) (hr : 3 ≤ r) (hs0 : 0 < s) (hs : Odd s)
    (c : ZMod s) (k : ℕ) (hk : k+1 < s*6) :
    (graph r s).Adj (tripleCycleOrder r s hr hs0 hs c ⟨k,by omega⟩).val
      (tripleCycleOrder r s hr hs0 hs c ⟨k+1,hk⟩).val := by
  change (graph r s).Adj
    (tripleCycleEquiv r s hr hs c (phaseIndex s 6 hs0 ⟨k,by omega⟩)).val
    (tripleCycleEquiv r s hr hs c (phaseIndex s 6 hs0 ⟨k+1,hk⟩)).val
  rw [phaseIndex_consecutive s 6 hs0 (by decide) k hk]
  exact tripleCycleEquiv_next_adj r s hr hs c _ _

theorem pairCycleOrder_wrap (r s : ℕ) (hr : 3 ≤ r) (hs0 : 0 < s) (hs : Odd s)
    (a : ZMod r) (c : ZMod s) :
    (graph r s).Adj (pairCycleOrder r s hr hs0 hs a c ⟨s*4-1,by omega⟩).val
      (pairCycleOrder r s hr hs0 hs a c ⟨0,by omega⟩).val := by
  change (graph r s).Adj
    (pairCycleEquiv r s hr hs a c (phaseIndex s 4 hs0 ⟨s*4-1,by omega⟩)).val
    (pairCycleEquiv r s hr hs a c (phaseIndex s 4 hs0 ⟨0,by omega⟩)).val
  rw [← phaseIndex_wrap s 4 hs0 (by decide)]
  exact pairCycleEquiv_next_adj r s hr hs a c _ _

theorem tripleCycleOrder_wrap (r s : ℕ) (hr : 3 ≤ r) (hs0 : 0 < s) (hs : Odd s)
    (c : ZMod s) :
    (graph r s).Adj (tripleCycleOrder r s hr hs0 hs c ⟨s*6-1,by omega⟩).val
      (tripleCycleOrder r s hr hs0 hs c ⟨0,by omega⟩).val := by
  change (graph r s).Adj
    (tripleCycleEquiv r s hr hs c (phaseIndex s 6 hs0 ⟨s*6-1,by omega⟩)).val
    (tripleCycleEquiv r s hr hs c (phaseIndex s 6 hs0 ⟨0,by omega⟩)).val
  rw [← phaseIndex_wrap s 6 hs0 (by decide)]
  exact tripleCycleEquiv_next_adj r s hr hs c _ _

theorem cutCycleOrder_consecutive {W : Type*} {N : ℕ}
    (G : SimpleGraph W) (hN : 2 ≤ N) (e : Fin N ≃ W)
    (hline : ∀ k (hk : k+1 < N),G.Adj (e ⟨k,by omega⟩) (e ⟨k+1,hk⟩))
    (hwrap : G.Adj (e ⟨N-1,by omega⟩) (e ⟨0,by omega⟩))
    (k : ℕ) (hk : k+1 < N) :
    G.Adj (cutCycleOrder (by omega) e ⟨k,by omega⟩)
      (cutCycleOrder (by omega) e ⟨k+1,hk⟩) := by
  change G.Adj (e (cutIndex N (by omega) ⟨k,by omega⟩))
    (e (cutIndex N (by omega) ⟨k+1,hk⟩))
  by_cases hz : k=0
  · subst k
    have h1 : cutIndex N (by omega) ⟨1,hk⟩=⟨N-1,by omega⟩ := by
      apply Fin.ext
      change (cutIndexFun N (by omega) ⟨1,hk⟩).val=N-1
      simp [cutIndexFun]
    rw [cutIndex_zero,h1]
    exact hwrap.symm
  · have hnz : k+1≠0 := by omega
    have h0 : cutIndex N (by omega) ⟨k,by omega⟩=⟨N-k,by omega⟩ := by
      apply Fin.ext
      change (cutIndexFun N (by omega) ⟨k,by omega⟩).val=N-k
      simp only [cutIndexFun,dif_neg hz]
    have h1 : cutIndex N (by omega) ⟨k+1,hk⟩=⟨N-(k+1),by omega⟩ := by
      apply Fin.ext
      change (cutIndexFun N (by omega) ⟨k+1,hk⟩).val=N-(k+1)
      simp only [cutIndexFun,dif_neg hnz]
    rw [h0,h1]
    have hh := (hline (N-(k+1)) (by omega)).symm
    have he : (⟨N-(k+1)+1,by omega⟩ : Fin N)=⟨N-k,by omega⟩ := by
      apply Fin.ext
      change N-(k+1)+1=N-k
      omega
    rw [he] at hh
    exact hh

theorem pairCutOrder_consecutive (r s : ℕ) (hr : 3 ≤ r) (hs0 : 0 < s) (hs : Odd s)
    (a : ZMod r) (c : ZMod s) (k : ℕ) (hk : k+1 < s*4) :
    (graph r s).Adj (pairCutOrder r s hr hs0 hs a c ⟨k,by omega⟩).val
      (pairCutOrder r s hr hs0 hs a c ⟨k+1,hk⟩).val := by
  let G := (graph r s).induce {v : Vertex r s | v.2.1=a ∨ v.2.1=a+1}
  exact cutCycleOrder_consecutive G (by omega) (pairCycleOrder r s hr hs0 hs a c)
    (pairCycleOrder_consecutive r s hr hs0 hs a c)
    (pairCycleOrder_wrap r s hr hs0 hs a c) k hk

theorem tripleCutOrder_consecutive (r s : ℕ) (hr : 3 ≤ r) (hs0 : 0 < s) (hs : Odd s)
    (c : ZMod s) (k : ℕ) (hk : k+1 < s*6) :
    (graph r s).Adj (tripleCutOrder r s hr hs0 hs c ⟨k,by omega⟩).val
      (tripleCutOrder r s hr hs0 hs c ⟨k+1,hk⟩).val := by
  let G := (graph r s).induce {v : Vertex r s | v.2.1=0 ∨ v.2.1=1 ∨ v.2.1=-1}
  exact cutCycleOrder_consecutive G (by omega) (tripleCycleOrder r s hr hs0 hs c)
    (tripleCycleOrder_consecutive r s hr hs0 hs c)
    (tripleCycleOrder_wrap r s hr hs0 hs c) k hk

noncomputable def pairCutWalk (r s : ℕ) (hr : 3 ≤ r) (hs0 : 0 < s) (hs : Odd s)
    (a : ZMod r) (c : ZMod s) :
    Σ x : Band r s (fun v => v=a ∨ v=a+1),
      Σ y : Band r s (fun v => v=a ∨ v=a+1),
        ((graph r s).induce {v : Vertex r s | v.2.1=a ∨ v.2.1=a+1}).Walk x y :=
  enumerationWalk _ (by omega : 0 < s*4) (pairCutOrder r s hr hs0 hs a c)
    (pairCutOrder_consecutive r s hr hs0 hs a c)

noncomputable def tripleCutWalk (r s : ℕ) (hr : 3 ≤ r) (hs0 : 0 < s) (hs : Odd s)
    (c : ZMod s) :
    Σ x : Band r s (fun v => v=0 ∨ v=1 ∨ v=-1),
      Σ y : Band r s (fun v => v=0 ∨ v=1 ∨ v=-1),
        ((graph r s).induce {v : Vertex r s | v.2.1=0 ∨ v.2.1=1 ∨ v.2.1=-1}).Walk x y :=
  enumerationWalk _ (by omega : 0 < s*6) (tripleCutOrder r s hr hs0 hs c)
    (tripleCutOrder_consecutive r s hr hs0 hs c)

theorem pairCutWalk_isHamiltonian (r s : ℕ) (hr : 3 ≤ r) (hs0 : 0 < s) (hs : Odd s)
    (a : ZMod r) (c : ZMod s) : (pairCutWalk r s hr hs0 hs a c).2.2.IsHamiltonian :=
  enumerationWalk_isHamiltonian _ _ _ _

theorem tripleCutWalk_isHamiltonian (r s : ℕ) (hr : 3 ≤ r) (hs0 : 0 < s) (hs : Odd s)
    (c : ZMod s) : (tripleCutWalk r s hr hs0 hs c).2.2.IsHamiltonian :=
  enumerationWalk_isHamiltonian _ _ _ _

#print axioms phaseIndex_consecutive
#print axioms phaseIndex_wrap
#print axioms cutCycleOrder_consecutive
#print axioms pairCutOrder_consecutive
#print axioms tripleCutOrder_consecutive
#print axioms pairCutWalk_isHamiltonian
#print axioms tripleCutWalk_isHamiltonian
end GillibertFairTraversal.OddGPCRT
