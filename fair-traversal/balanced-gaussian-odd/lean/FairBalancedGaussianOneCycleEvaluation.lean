import FairBalancedGaussianOneCycleOrder

/-! SOURCE ONLY: evaluation of the actual bijective chart in GP coordinates. -/
namespace GillibertFairTraversal.BalancedGaussianOne

theorem labelChart_int_eval (T : ℕ) (hT : 0 < T) (i : PairIndex T) (p : Fin 2) :
    (labelChart T hT (i,p)).val=
      (((p.val:ℤ)+2*signedPairCoord T i+1 : ℤ) : ZMod (vertexModulus T)) := by
  have hb := signedPairCoord_bounds T hT i
  have hv : ((pairMap T hT i).val:ℤ)=signedPairCoord T i :=
    Int.toNat_of_nonneg hb.1
  have hc := congrArg (fun z : ℤ => (z : ZMod (vertexModulus T))) hv
  change ((p.val+2*(pairMap T hT i).val+1:ℕ):ZMod (vertexModulus T))=_
  push_cast at hc ⊢
  rw [hc]

theorem modulus_zero (T : ℕ) (hT : 0 < T) :
    ((2*intPairCount T+1 : ℤ) : ZMod (vertexModulus T))=0 := by
  have he : (vertexModulus T:ℤ)=2*intPairCount T+1 := by
    unfold vertexModulus
    push_cast
    rw [pairCount_cast T]
  rw [← he]
  norm_cast
  exact ZMod.natCast_self _

def wordLabel (T : ℕ) (d : Fin T) (q : LocalPairIndex d.val)
    (b : Bool) (p : Fin 2) : ℤ :=
  let a := 2*basePairCoord T ⟨d,(q,false)⟩+1
  if b then -a-p.val else a+p.val

theorem signed_label_eval (T : ℕ) (hT : 0 < T) (d : Fin T)
    (q : LocalPairIndex d.val) (b : Bool) (p : Fin 2) :
    (labelChart T hT (⟨d,(q,b)⟩,signLabelEquiv b p)).val=
      ((wordLabel T d q b p : ℤ) : ZMod (vertexModulus T)) := by
  rw [labelChart_int_eval]
  have hn := modulus_zero T hT
  cases q <;> cases b <;> fin_cases p <;>
    simp [wordLabel,signedPairCoord,basePairCoord,signLabelEquiv,
      BalancedGaussian.signLabelEquiv] <;>
    push_cast at *
  all_goals try ring
  all_goals linear_combination hn

noncomputable def actualCycleVertex (T : ℕ) (hT : 0 < T) (d : Fin T)
    (i : Fin (cycleSize d.val)) : Bool × ZMod (vertexModulus T) :=
  let v := cycleVertexAt T hT d i
  (v.1,v.2.val)

theorem actualCycleVertex_injective (T : ℕ) (hT : 0 < T) (d : Fin T) :
    Function.Injective (actualCycleVertex T hT d) := by
  intro i j he
  apply cycleVertexAt_injective T hT d
  refine Prod.ext ?_ ?_
  · exact congrArg (fun z : Bool × ZMod (vertexModulus T) => z.1) he
  · apply Subtype.ext
    exact congrArg (fun z : Bool × ZMod (vertexModulus T) => z.2) he

theorem actualCycleVertex_eval (T : ℕ) (hT : 0 < T) (d : Fin T)
    (q : LocalPairIndex d.val) (b : Bool) (j : Fin 4) :
    actualCycleVertex T hT d ((cycleIndexOrder d.val).symm ((q,b),j))=
      ((quartetCode j).1,
        ((wordLabel T d q b (quartetCode j).2 : ℤ) : ZMod (vertexModulus T))) := by
  simp only [actualCycleVertex,cycleVertexAt,Equiv.apply_symm_apply,
    cycleVertexChart,cycleChartCode,nonzeroVertexChart,Equiv.prodCongr_apply,
    Equiv.refl_apply,Prod.map]
  rw [signed_label_eval]

theorem first_pair_index (d : ℕ) :
    cycleIndexOrder d ⟨1,by unfold cycleSize; omega⟩=
      ((Sum.inl (0 : Fin (2*d+2)),false),(1 : Fin 4)) := by
  apply (cycleIndexOrder d).symm.injective
  simp only [Equiv.symm_apply_apply]
  apply Fin.ext
  rfl

theorem second_pair_index (d : ℕ) :
    cycleIndexOrder d ⟨2,by unfold cycleSize; omega⟩=
      ((Sum.inl (0 : Fin (2*d+2)),false),(2 : Fin 4)) := by
  apply (cycleIndexOrder d).symm.injective
  simp only [Equiv.symm_apply_apply]
  apply Fin.ext
  rfl

theorem actualCycleVertex_one (T : ℕ) (hT : 0 < T) (d : Fin T) :
    actualCycleVertex T hT d ⟨1,by unfold cycleSize; omega⟩=
      (false,((startLabel T d.val : ℤ) : ZMod (vertexModulus T))) := by
  have he := actualCycleVertex_eval T hT d (Sum.inl 0) false (1 : Fin 4)
  rw [← first_pair_index] at he
  simp only [Equiv.symm_apply_apply] at he
  have hl : (2*((T:ℤ)-1-d.val)+1) = 2*T-1-2*d.val := by ring
  simpa [wordLabel,basePairCoord,coordA,startLabel,quartetCode,
    BalancedGaussian.quartetCode,hl] using he

theorem actualCycleVertex_two (T : ℕ) (hT : 0 < T) (d : Fin T) :
    actualCycleVertex T hT d ⟨2,by unfold cycleSize; omega⟩=
      (false,((startLabel T d.val+1 : ℤ) : ZMod (vertexModulus T))) := by
  have he := actualCycleVertex_eval T hT d (Sum.inl 0) false (2 : Fin 4)
  rw [← second_pair_index] at he
  simp only [Equiv.symm_apply_apply] at he
  have hl : (2*((T:ℤ)-1-d.val)+1) = 2*T-1-2*d.val := by ring
  simpa [wordLabel,basePairCoord,coordA,startLabel,quartetCode,
    BalancedGaussian.quartetCode,hl] using he

#print axioms actualCycleVertex_injective
#print axioms actualCycleVertex_one
#print axioms actualCycleVertex_two
end GillibertFairTraversal.BalancedGaussianOne
