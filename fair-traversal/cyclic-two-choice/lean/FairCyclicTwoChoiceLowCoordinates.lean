import FairCyclicTwoChoiceMacroCoordinates
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Tactic.FinCases

/-! SOURCE ONLY. Direct LOW coordinates, not a cut-cycle assumption.
The omitted color determines the endpoint; the other color is used mu times. -/
namespace GillibertFairTraversal.CyclicTwoChoice

def otherChoice {c mu : ℕ} (alpha beta : ZMod c → ZMod mu)
    (choice : ZMod c → Bool) (i : ZMod c) : ZMod mu :=
  if choice i then alpha i else beta i

def lowDelta {c mu : ℕ} (alpha beta : ZMod c → ZMod mu)
    (choice : ZMod c → Bool) (i : ZMod c) : ZMod mu :=
  otherChoice alpha beta choice i-fixedChoice alpha beta choice i

theorem lowDelta_isUnit {c mu : ℕ} (alpha beta : ZMod c → ZMod mu)
    (choice : ZMod c → Bool) (hunits : ∀ i,IsUnit (beta i-alpha i)) (i : ZMod c) :
    IsUnit (lowDelta alpha beta choice i) := by
  cases hi : choice i
  · simpa [lowDelta,otherChoice,fixedChoice,hi] using hunits i
  · have hh := (hunits i).neg
    simpa [lowDelta,otherChoice,fixedChoice,hi,neg_sub] using hh

noncomputable def lowUnit {c mu : ℕ} (alpha beta : ZMod c → ZMod mu)
    (choice : ZMod c → Bool) (hunits : ∀ i,IsUnit (beta i-alpha i)) (i : ZMod c) :
    (ZMod mu)ˣ := Classical.choose (lowDelta_isUnit alpha beta choice hunits i)

@[simp] theorem lowUnit_val {c mu : ℕ} (alpha beta : ZMod c → ZMod mu)
    (choice : ZMod c → Bool) (hunits : ∀ i,IsUnit (beta i-alpha i)) (i : ZMod c) :
    (lowUnit alpha beta choice hunits i : ZMod mu)=lowDelta alpha beta choice i :=
  Classical.choose_spec (lowDelta_isUnit alpha beta choice hunits i)

def lowSideCode : Fin 2 ≃ Bool where
  toFun r := decide (r.val=1)
  invFun b := if b then 1 else 0
  left_inv r := by fin_cases r <;> rfl
  right_inv b := by cases b <;> rfl

def lowAffineEquiv (mu : ℕ) (u : (ZMod mu)ˣ) (q : ZMod mu) :
    ZMod mu ≃ ZMod mu where
  toFun x := q+(u : ZMod mu)*x
  invFun x := ((u⁻¹ : (ZMod mu)ˣ) : ZMod mu)*(x-q)
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]

def lowSideShear (mu : ℕ) (other : ZMod mu) : Bool × ZMod mu ≃ Bool × ZMod mu where
  toFun x := (x.1,if x.1 then x.2+other else x.2)
  invFun x := (x.1,if x.1 then x.2-other else x.2)
  left_inv := by rintro ⟨b,x⟩; cases b <;> simp
  right_inv := by rintro ⟨b,x⟩; cases b <;> simp

def lowPortEquiv (mu : ℕ) [NeZero mu] (u : (ZMod mu)ˣ) (q other : ZMod mu) :
    Fin mu × Fin 2 ≃ Bool × ZMod mu :=
  (Equiv.prodComm _ _).trans
    ((Equiv.prodCongr lowSideCode
      ((ZMod.finEquiv mu).toEquiv.trans (lowAffineEquiv mu u q))).trans
        (lowSideShear mu other))

theorem lowPortEquiv_left (mu : ℕ) [NeZero mu] (u : (ZMod mu)ˣ) (q other : ZMod mu)
    (j : Fin mu) : lowPortEquiv mu u q other (j,0)=(false,q+(u : ZMod mu)*(j.val : ZMod mu)) := by
  simp [lowPortEquiv,lowSideCode,lowAffineEquiv,lowSideShear,
    CyclicVoltage.residue_fin_eq_natCast]

theorem lowPortEquiv_right (mu : ℕ) [NeZero mu] (u : (ZMod mu)ˣ) (q other : ZMod mu)
    (j : Fin mu) : lowPortEquiv mu u q other (j,1)=
      (true,q+(u : ZMod mu)*(j.val : ZMod mu)+other) := by
  simp [lowPortEquiv,lowSideCode,lowAffineEquiv,lowSideShear,
    CyclicVoltage.residue_fin_eq_natCast]

def lowBlockEquiv (c : ℕ) [NeZero c] (branch : ZMod c) : Fin c ≃ ZMod c where
  toFun i := branch+1+ZMod.finEquiv c i
  invFun i := (ZMod.finEquiv c).symm (i-branch-1)
  left_inv i := by simp [sub_eq_add_neg,add_assoc,add_comm,add_left_comm]
  right_inv i := by simp [sub_eq_add_neg,add_assoc,add_comm,add_left_comm]

@[simp] theorem lowBlockEquiv_apply (c : ℕ) [NeZero c] (branch : ZMod c) (i : Fin c) :
    lowBlockEquiv c branch i=blockAt branch i.val := by
  simp [lowBlockEquiv,blockAt,CyclicVoltage.residue_fin_eq_natCast]

noncomputable def lowVertexChart (c mu : ℕ) [NeZero c] [NeZero mu]
    (alpha beta : ZMod c → ZMod mu) (choice : ZMod c → Bool) (branch : ZMod c)
    (hunits : ∀ i,IsUnit (beta i-alpha i)) : Fin c × (Fin mu × Fin 2) ≃ Vertex c mu where
  toFun z :=
    let i := lowBlockEquiv c branch z.1
    let v := lowPortEquiv mu (lowUnit alpha beta choice hunits i)
      (macroPrefix alpha beta choice branch z.1.val) (otherChoice alpha beta choice i) z.2
    ((i,v.1),v.2)
  invFun v :=
    let i := (lowBlockEquiv c branch).symm v.1.1
    (i,(lowPortEquiv mu (lowUnit alpha beta choice hunits v.1.1)
      (macroPrefix alpha beta choice branch i.val)
        (otherChoice alpha beta choice v.1.1)).symm (v.1.2,v.2))
  left_inv := by
    rintro ⟨i,j,r⟩
    simp only [Equiv.symm_apply_apply,Prod.mk.eta]
  right_inv := by
    rintro ⟨⟨i,b⟩,x⟩
    simp only [Equiv.apply_symm_apply,Prod.mk.eta]

noncomputable def lowVertexOrder (c mu : ℕ) [NeZero c] [NeZero mu]
    (alpha beta : ZMod c → ZMod mu) (choice : ZMod c → Bool) (branch : ZMod c)
    (hunits : ∀ i,IsUnit (beta i-alpha i)) : Fin (c*(mu*2)) ≃ Vertex c mu :=
  (finProdFinEquiv.symm.trans
    (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)).trans
      (lowVertexChart c mu alpha beta choice branch hunits)

theorem lowVertexOrder_left (c mu : ℕ) [NeZero c] [NeZero mu]
    (alpha beta : ZMod c → ZMod mu) (choice : ZMod c → Bool) (branch : ZMod c)
    (hunits : ∀ i,IsUnit (beta i-alpha i)) (i : Fin c) (j : Fin mu) :
    lowVertexOrder c mu alpha beta choice branch hunits
      (finProdFinEquiv (i,finProdFinEquiv (j,(0 : Fin 2))))=
      leftPort (blockAt branch i.val) (macroPrefix alpha beta choice branch i.val+
        lowDelta alpha beta choice (blockAt branch i.val)*(j.val : ZMod mu)) := by
  simp [lowVertexOrder,lowVertexChart,lowPortEquiv_left,leftPort]

theorem lowVertexOrder_right (c mu : ℕ) [NeZero c] [NeZero mu]
    (alpha beta : ZMod c → ZMod mu) (choice : ZMod c → Bool) (branch : ZMod c)
    (hunits : ∀ i,IsUnit (beta i-alpha i)) (i : Fin c) (j : Fin mu) :
    lowVertexOrder c mu alpha beta choice branch hunits
      (finProdFinEquiv (i,finProdFinEquiv (j,(1 : Fin 2))))=
      rightPort (blockAt branch i.val) (macroPrefix alpha beta choice branch i.val+
        lowDelta alpha beta choice (blockAt branch i.val)*(j.val : ZMod mu)+
          otherChoice alpha beta choice (blockAt branch i.val)) := by
  simp [lowVertexOrder,lowVertexChart,lowPortEquiv_right,rightPort]

#print axioms lowDelta_isUnit
#print axioms lowPortEquiv
#print axioms lowVertexChart
#print axioms lowVertexOrder_left
#print axioms lowVertexOrder_right
end GillibertFairTraversal.CyclicTwoChoice
