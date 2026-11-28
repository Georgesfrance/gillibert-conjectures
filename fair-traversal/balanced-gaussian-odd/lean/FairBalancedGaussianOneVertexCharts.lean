import FairBalancedGaussianOnePairEquiv
import FairBalancedGaussianVertexCharts

/-! SOURCE ONLY, K=4T+1. Generic nonzero-label/quartet equivalences are
reused, while the pair partition and actual parameters are this branch's. -/
namespace GillibertFairTraversal.BalancedGaussianOne

def vertexModulus (T : ℕ) : ℕ := 2*pairCount T+1
def innerParameter (T : ℕ) : ℕ := 4*T+1
abbrev quartetCode := BalancedGaussian.quartetCode
abbrev signLabelEquiv := BalancedGaussian.signLabelEquiv

noncomputable def labelChart (T : ℕ) (hT : 0 < T) :
    PairIndex T × Fin 2 ≃ {z : ZMod (vertexModulus T) // z≠0} :=
  (Equiv.prodCongr (pairEquiv T hT) (Equiv.refl (Fin 2))).trans
    (finProdFinEquiv.trans
      ((finCongr (by omega : pairCount T*2=2*pairCount T)).trans
        (BalancedGaussian.nonzeroLabelEquiv (pairCount T))))

noncomputable def nonzeroVertexChart (T : ℕ) (hT : 0 < T) :
    Bool × (PairIndex T × Fin 2) ≃ Bool × {z : ZMod (vertexModulus T) // z≠0} :=
  Equiv.prodCongr (Equiv.refl Bool) (labelChart T hT)

abbrev LocalPairIndex (d : ℕ) := Fin (2*d+2) ⊕ Fin (2*d+1)

def cycleChartCode (T : ℕ) (d : Fin T)
    (i : (LocalPairIndex d.val × Bool) × Fin 4) : Bool × (PairIndex T × Fin 2) :=
  let q := quartetCode i.2
  (q.1,(⟨d,i.1⟩,signLabelEquiv i.1.2 q.2))

theorem cycleChartCode_injective (T : ℕ) (d : Fin T) :
    Function.Injective (cycleChartCode T d) := by
  rintro ⟨⟨q,b⟩,j⟩ ⟨⟨r,c⟩,k⟩ he
  have hpair := congrArg (fun z : Bool × (PairIndex T × Fin 2) => z.2.1) he
  change (⟨d,(q,b)⟩ : PairIndex T) = ⟨d,(r,c)⟩ at hpair
  have hs : (q,b)=(r,c) := by simpa using hpair
  have hq := congrArg Prod.fst hs
  have hb := congrArg Prod.snd hs
  change q = r at hq
  change b = c at hb
  subst r
  subst c
  have hl := congrArg Prod.fst he
  have hp := congrArg (fun z => z.2.2) he
  have hk : quartetCode j=quartetCode k :=
    Prod.ext hl ((signLabelEquiv b).injective hp)
  have hj := quartetCode.injective hk
  subst k
  rfl

noncomputable def cycleVertexChart (T : ℕ) (hT : 0 < T) (d : Fin T)
    (i : (LocalPairIndex d.val × Bool) × Fin 4) :
    Bool × {z : ZMod (vertexModulus T) // z≠0} :=
  nonzeroVertexChart T hT (cycleChartCode T d i)

theorem cycleVertexChart_injective (T : ℕ) (hT : 0 < T) (d : Fin T) :
    Function.Injective (cycleVertexChart T hT d) :=
  (nonzeroVertexChart T hT).injective.comp (cycleChartCode_injective T d)

#print axioms labelChart
#print axioms cycleVertexChart_injective
end GillibertFairTraversal.BalancedGaussianOne
