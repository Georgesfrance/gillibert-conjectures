import FairBalancedGaussianPairEquiv
import FairGeneralizedPetersenRimEdges
import Mathlib.Tactic.FinCases

/-! SOURCE ONLY. Actual nonzero labels and vertex charts, no path premises. -/
namespace GillibertFairTraversal.BalancedGaussian

def vertexModulus (T : ℕ) : ℕ := 2*pairCount T+1
def innerParameter (T : ℕ) : ℕ := 4*T-1

def nonzeroLabelEquiv (m : ℕ) : Fin (2*m) ≃ {z : ZMod (2*m+1) // z≠0} := by
  letI : NeZero (2*m+1) := ⟨by omega⟩
  refine
    { toFun := fun i => ⟨((i.val+1 : ℕ) : ZMod (2*m+1)),?_⟩
      invFun := fun z => ⟨z.val.val-1,?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro hz
    have hv := congrArg ZMod.val hz
    have hi := i.isLt
    simp only [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : i.val+1<2*m+1),
      ZMod.val_zero] at hv
    omega
  · have hz : z.val.val<2*m+1 := ZMod.val_lt z.val
    have hn : z.val.val≠0 := by
      intro he
      have hh := ZMod.natCast_zmod_val z.val
      rw [he] at hh
      exact z.property hh.symm
    omega
  · intro i
    apply Fin.ext
    have hi := i.isLt
    simp only [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : i.val+1<2*m+1)]
    omega
  · intro z
    apply Subtype.ext
    have hn : z.val.val≠0 := by
      intro he
      have hh := ZMod.natCast_zmod_val z.val
      rw [he] at hh
      exact z.property hh.symm
    have he : z.val.val-1+1=z.val.val := by omega
    change ((z.val.val-1+1 : ℕ) : ZMod (2*m+1)) = z.val
    rw [he]
    exact ZMod.natCast_zmod_val z.val

noncomputable def labelChart (T : ℕ) (hT : 0 < T) :
    PairIndex T × Fin 2 ≃ {z : ZMod (vertexModulus T) // z≠0} :=
  (Equiv.prodCongr (pairEquiv T hT) (Equiv.refl (Fin 2))).trans
    (finProdFinEquiv.trans
      ((finCongr (by omega : pairCount T*2=2*pairCount T)).trans
        (nonzeroLabelEquiv (pairCount T))))

noncomputable def nonzeroVertexChart (T : ℕ) (hT : 0 < T) :
    Bool × (PairIndex T × Fin 2) ≃
      Bool × {z : ZMod (vertexModulus T) // z≠0} :=
  Equiv.prodCongr (Equiv.refl Bool) (labelChart T hT)

/-- The quartet is v_a,u_a,u_b,v_b. -/
def quartetCode : Fin 4 ≃ Bool × Fin 2 where
  toFun j := if j.val=0 then (true,0) else if j.val=1 then (false,0)
    else if j.val=2 then (false,1) else (true,1)
  invFun z := if z.2.val=0 then (if z.1 then 0 else 1)
    else (if z.1 then 3 else 2)
  left_inv := by intro j; fin_cases j <;> decide
  right_inv := by rintro ⟨b,j⟩; cases b <;> fin_cases j <;> decide

def signLabelEquiv (b : Bool) : Fin 2 ≃ Fin 2 :=
  if b then Fin.revPerm else Equiv.refl _

@[simp] theorem signLabelEquiv_involutive (b : Bool) :
    Function.Involutive (signLabelEquiv b) := by
  intro i
  cases b <;> simp [signLabelEquiv]

abbrev LocalPairIndex (d : ℕ) := Fin (2*d+1) ⊕ Fin (2*d)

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

#print axioms nonzeroLabelEquiv
#print axioms labelChart
#print axioms cycleVertexChart_injective
end GillibertFairTraversal.BalancedGaussian
