import FairBalancedGaussianOneGlobalPartition
import FairBalancedGaussianOneRawWordCoordinates
import FairCyclicVoltageIndexStep

/-! SOURCE ONLY. The four-leg successor calculation uses actual GP edges. -/
namespace GillibertFairTraversal.BalancedGaussianOne
open SimpleGraph

theorem actualCycleVertex_raw (T : ℕ) (hT : 0 < T) (d : Fin T)
    (i : Fin (cycleSize d.val)) :
    actualCycleVertex T hT d i=rawWordVertex T d.val i.val := by
  obtain ⟨⟨⟨q,b⟩,j⟩,rfl⟩ := (cycleIndexOrder d.val).symm.surjective i
  rw [actualCycleVertex_eval]
  obtain ⟨hdiv,hmod⟩ := cycleIndexOrder_inverse_div_mod d.val q b j
  simp only [rawWordVertex,hdiv,hmod]
  have hfirst := rawPairFirst_wordLabel T d q b
  have hsecond := rawPairSecond_wordLabel T d q b
  simp at hfirst hsecond
  fin_cases j <;> simp [quartetCode,BalancedGaussian.quartetCode,hfirst,hsecond]

theorem cast_inner_of_difference (T : ℕ) (hT : 0 < T) (a b : ℤ)
    (he : b-a=stepLabel T ∨ b-a= -stepLabel T) :
    (GeneralizedPetersen.graph (vertexModulus T) (innerParameter T)).Adj
      (true,(a : ZMod (vertexModulus T))) (true,(b : ZMod (vertexModulus T))) := by
  rcases he with he | he
  · have hb : b=a+stepLabel T := by linarith
    rw [hb]
    exact actual_inner_step T hT a
  · have ha : a=b+stepLabel T := by linarith
    rw [ha]
    exact (actual_inner_step T hT b).symm

theorem rawWordVertex_cyclic_adj (T : ℕ) (hT : 0 < T) (d : ℕ)
    (i : ℕ) (hi : i<cycleSize d) :
    (GeneralizedPetersen.graph (vertexModulus T) (innerParameter T)).Adj
      (rawWordVertex T d i)
      (rawWordVertex T d (if i+1<cycleSize d then i+1 else 0)) := by
  have hr := Nat.mod_lt i (by decide : 0<4)
  have hd := Nat.mod_add_div i 4
  have hp : ((i/4:ℕ):ℤ) < 2*(4*(d:ℤ)+3) := by
    unfold cycleSize at hi
    omega
  have hs := raw_pair_seam T d ((i/4:ℕ):ℤ) (by positivity) hp
  rcases CyclicVoltage.successor_quotient_remainder i 4 (by decide) with
    ⟨hinside,hquot,hrem⟩ | ⟨hlast,hquot,hrem⟩
  · have hinext : i+1<cycleSize d := by unfold cycleSize at *; omega
    rw [if_pos hinext]
    have hc : i%4=0 ∨ i%4=1 ∨ i%4=2 := by omega
    rcases hc with hc | hc | hc
    · simp [rawWordVertex,hc,hquot,hrem]
      exact (GeneralizedPetersen.spoke_adj _ _ _).symm
    · simp only [rawWordVertex,hc,hquot,hrem]
      by_cases hsign : ((i/4:ℕ):ℤ)<4*(d:ℤ)+3
      · have he : rawPairSecond T d ((i/4:ℕ):ℤ) =
            rawPairFirst T d ((i/4:ℕ):ℤ)+1 := by rw [rawPairSecond,if_pos hsign]
        rw [he]
        simpa [Int.cast_add,Int.cast_one] using
          actual_outer_pair T hT (rawPairFirst T d ((i/4:ℕ):ℤ))
      · have he : rawPairSecond T d ((i/4:ℕ):ℤ) =
            rawPairFirst T d ((i/4:ℕ):ℤ)-1 := by rw [rawPairSecond,if_neg hsign]; ring
        rw [he]
        have hh := (actual_outer_pair T hT (rawPairFirst T d ((i/4:ℕ):ℤ)-1)).symm
        simpa [Int.cast_sub,Int.cast_one,sub_add_cancel] using hh
    · simp [rawWordVertex,hc,hquot,hrem]
      exact GeneralizedPetersen.spoke_adj _ _ _
  · have hc : i%4=3 := by omega
    by_cases hinext : i+1<cycleSize d
    · have hpnext : (((i+1)/4:ℕ):ℤ)=rawPairNext d ((i/4:ℕ):ℤ) := by
        unfold rawPairNext cycleSize at *
        split_ifs <;> omega
      simp only [if_pos hinext,rawWordVertex,hc,hquot,hrem]
      apply cast_inner_of_difference T hT
      rw [← hpnext] at hs
      simpa only [hquot,Nat.cast_add,Nat.cast_one] using hs
    · have hpnext : rawPairNext d ((i/4:ℕ):ℤ)=0 := by
        unfold rawPairNext cycleSize at *
        split_ifs <;> omega
      simp only [if_neg hinext,rawWordVertex,hc]
      norm_num
      apply cast_inner_of_difference T hT
      rw [hpnext] at hs
      exact hs

theorem actualCycleVertex_cyclic_adj (T : ℕ) (hT : 0 < T) (d : Fin T)
    (i : Fin (cycleSize d.val)) :
    (GeneralizedPetersen.graph (vertexModulus T) (innerParameter T)).Adj
      (actualCycleVertex T hT d i)
      (actualCycleVertex T hT d (OddGPCRT.cyclicNextIndex (by unfold cycleSize; omega) i)) := by
  rw [actualCycleVertex_raw,actualCycleVertex_raw]
  have hh := rawWordVertex_cyclic_adj T hT d.val i.val i.isLt
  by_cases hi : i.val+1 < cycleSize d.val
  · simpa only [OddGPCRT.cyclicNextIndex,dif_pos hi,if_pos hi] using hh
  · simpa only [OddGPCRT.cyclicNextIndex,dif_neg hi,if_neg hi] using hh

#print axioms raw_pair_seam
#print axioms actualCycleVertex_raw
#print axioms actualCycleVertex_cyclic_adj
end GillibertFairTraversal.BalancedGaussianOne
