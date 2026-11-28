import FairBalancedGaussianOneCycleEvaluation

/-! SOURCE ONLY. The actual cycle vertices partition all nonzero vertices. -/
namespace GillibertFairTraversal.BalancedGaussianOne

noncomputable def allCycleVertex (T : ℕ) (hT : 0 < T)
    (i : Σ d : Fin T, Fin (cycleSize d.val)) :
    Bool × {z : ZMod (vertexModulus T) // z≠0} :=
  cycleVertexAt T hT i.1 i.2

theorem allCycleVertex_injective (T : ℕ) (hT : 0 < T) :
    Function.Injective (allCycleVertex T hT) := by
  rintro ⟨d,i⟩ ⟨e,j⟩ he
  have hc := (nonzeroVertexChart T hT).injective he
  have hd := congrArg (fun z => z.2.1.1) hc
  change d=e at hd
  subst e
  have hij : i=j := cycleVertexAt_injective T hT d he
  subst j
  rfl

theorem allCycleVertex_surjective (T : ℕ) (hT : 0 < T) :
    Function.Surjective (allCycleVertex T hT) := by
  intro v
  obtain ⟨⟨layer,⟨⟨d,q,b⟩,p⟩⟩,rfl⟩ := (nonzeroVertexChart T hT).surjective v
  let j : Fin 4 := quartetCode.symm (layer,(signLabelEquiv b).symm p)
  let i := (cycleIndexOrder d.val).symm ((q,b),j)
  refine ⟨⟨d,i⟩,?_⟩
  simp [allCycleVertex,cycleVertexAt,i,cycleVertexChart,cycleChartCode,j]

noncomputable def allCycleVertexEquiv (T : ℕ) (hT : 0 < T) :
    (Σ d : Fin T, Fin (cycleSize d.val)) ≃
      Bool × {z : ZMod (vertexModulus T) // z≠0} :=
  Equiv.ofBijective (allCycleVertex T hT)
    ⟨allCycleVertex_injective T hT,allCycleVertex_surjective T hT⟩

def zeroSplitEquiv (n : ℕ) :
    Bool ⊕ (Bool × {z : ZMod n // z≠0}) ≃ Bool × ZMod n where
  toFun
    | Sum.inl b => (b,0)
    | Sum.inr v => (v.1,v.2.val)
  invFun v := if hz : v.2=0 then Sum.inl v.1 else Sum.inr (v.1,⟨v.2,hz⟩)
  left_inv := by
    rintro (b | ⟨b,z,hz⟩)
    · simp
    · simp [hz]
  right_inv := by
    rintro ⟨b,z⟩
    by_cases hz : z=0 <;> simp [hz]

noncomputable def completeVertexEquiv (T : ℕ) (hT : 0 < T) :
    Bool ⊕ (Σ d : Fin T, Fin (cycleSize d.val)) ≃ Bool × ZMod (vertexModulus T) :=
  (Equiv.sumCongr (Equiv.refl Bool) (allCycleVertexEquiv T hT)).trans
    (zeroSplitEquiv (vertexModulus T))

#print axioms allCycleVertex_injective
#print axioms allCycleVertex_surjective
#print axioms allCycleVertexEquiv
#print axioms completeVertexEquiv
end GillibertFairTraversal.BalancedGaussianOne
