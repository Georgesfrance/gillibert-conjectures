import FairDihedralTwoCycleGraph
import FairCyclicVoltageResidueStep
import FairCyclicVoltageIndexStep
import FairOddGPCRTLinearEdges
import Mathlib.Algebra.Group.Units.Equiv

/-! SOURCE ONLY. A constructed cyclic order of each actual dihedral
rim, followed by its cut order. No cycle or Hamilton path is assumed. -/
namespace GillibertFairTraversal.DihedralTwoCycle
open SimpleGraph
open CyclicVoltage OddGPCRT

def rimKindCode : Fin 2 ≃ Bool where
  toFun i := decide (i.val=1)
  invFun b := if b then 1 else 0
  left_inv i := by fin_cases i <;> rfl
  right_inv b := by cases b <;> rfl

def rimChart (m : ℕ) (C : ZMod m) (u : (ZMod m)ˣ) :
    Bool × ZMod m ≃ DihedralGroup m where
  toFun x := if x.1 then DihedralGroup.sr (C-(u : ZMod m)*x.2)
    else DihedralGroup.r ((u : ZMod m)*x.2)
  invFun
    | DihedralGroup.r i => (false,((u⁻¹ : (ZMod m)ˣ) : ZMod m)*i)
    | DihedralGroup.sr i => (true,((u⁻¹ : (ZMod m)ˣ) : ZMod m)*(C-i))
  left_inv := by
    rintro ⟨b,i⟩
    cases b <;> simp [← mul_assoc]
  right_inv := by
    rintro (i | i) <;> simp [← mul_assoc]

def rimCycleOrder (m : ℕ) [NeZero m] (C : ZMod m) (u : (ZMod m)ˣ) :
    Fin (m*2) ≃ DihedralGroup m :=
  (finProdFinEquiv.symm : Fin (m*2) ≃ Fin m × Fin 2) |>.trans
    (Equiv.prodCongr (ZMod.finEquiv m).toEquiv rimKindCode) |>.trans
    (Equiv.prodComm _ _) |>.trans (rimChart m C u)

theorem rimCycleOrder_even (m : ℕ) [NeZero m] (C : ZMod m) (u : (ZMod m)ˣ)
    (j : Fin m) :
    rimCycleOrder m C u (finProdFinEquiv (j,(0 : Fin 2)))=
      DihedralGroup.r ((u : ZMod m)*(j.val : ZMod m)) := by
  simp only [rimCycleOrder,Equiv.trans_apply,Equiv.symm_apply_apply,
    Equiv.prodCongr_apply,Equiv.refl_apply,Equiv.prodComm_apply]
  change DihedralGroup.r ((u : ZMod m)*((ZMod.finEquiv m) j)) =
    DihedralGroup.r ((u : ZMod m)*(j.val : ZMod m))
  rw [residue_fin_eq_natCast]

theorem rimCycleOrder_odd (m : ℕ) [NeZero m] (C : ZMod m) (u : (ZMod m)ˣ)
    (j : Fin m) :
    rimCycleOrder m C u (finProdFinEquiv (j,(1 : Fin 2)))=
      DihedralGroup.sr (C-(u : ZMod m)*(j.val : ZMod m)) := by
  simp only [rimCycleOrder,Equiv.trans_apply,Equiv.symm_apply_apply,
    Equiv.prodCongr_apply,Equiv.refl_apply,Equiv.prodComm_apply]
  change DihedralGroup.sr (C-(u : ZMod m)*((ZMod.finEquiv m) j)) =
    DihedralGroup.sr (C-(u : ZMod m)*(j.val : ZMod m))
  rw [residue_fin_eq_natCast]

theorem rimDifference_isUnit (m : ℕ) (A B : ZMod m) (hAB : IsUnit (B-A))
    (b c : Bool) :
    IsUnit (reflectionIndex A B b (!c)-reflectionIndex A B b c) := by
  cases b <;> cases c
  · simpa [reflectionIndex] using (isUnit_one : IsUnit (1 : ZMod m))
  · simpa [reflectionIndex] using (isUnit_one : IsUnit (1 : ZMod m)).neg
  · simpa [reflectionIndex] using hAB
  · simpa [reflectionIndex,neg_sub] using hAB.neg

noncomputable def rimUnit (m : ℕ) (A B : ZMod m) (hAB : IsUnit (B-A))
    (b c : Bool) : (ZMod m)ˣ := (rimDifference_isUnit m A B hAB b c).unit

theorem rimUnit_val (m : ℕ) (A B : ZMod m) (hAB : IsUnit (B-A)) (b c : Bool) :
    (rimUnit m A B hAB b c : ZMod m)=
      reflectionIndex A B b (!c)-reflectionIndex A B b c :=
  (rimDifference_isUnit m A B hAB b c).unit_spec

theorem rimCycleOrder_consecutive (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (A B : ZMod m) (b c : Bool) (u : (ZMod m)ˣ)
    (hu : (u : ZMod m)=reflectionIndex A B b (!c)-reflectionIndex A B b c)
    (k : ℕ) (hk : k+1 < m*2) :
    (graph m A B).Adj
      (b,rimCycleOrder m (reflectionIndex A B b c) u ⟨k,by omega⟩)
      (b,rimCycleOrder m (reflectionIndex A B b c) u ⟨k+1,hk⟩) := by
  let j : Fin m := ⟨k/2,quotient_lt_of_index_lt k m 2 (by decide) (by omega)⟩
  let r : Fin 2 := ⟨k%2,Nat.mod_lt k (by decide)⟩
  have hindex : finProdFinEquiv (j,r)=(⟨k,by omega⟩ : Fin (m*2)) := by
    apply Fin.ext
    exact Nat.mod_add_div k 2
  rcases successor_quotient_remainder k 2 (by decide) with hs | hs
  · have hr : r=0 := by apply Fin.ext; change k%2=0; omega
    have hnext : finProdFinEquiv (j,(1 : Fin 2))=(⟨k+1,hk⟩ : Fin (m*2)) := by
      apply Fin.ext
      change 1+2*(k/2)=k+1
      have hh := Nat.mod_add_div k 2
      omega
    rw [← hindex,hr,← hnext,rimCycleOrder_even,rimCycleOrder_odd]
    exact rim_adj_r m A B b c _
  · have hj : k/2+1 < m := by
      rw [← hs.2.1]
      exact quotient_lt_of_index_lt (k+1) m 2 (by decide) hk
    let j' : Fin m := ⟨j.val+1,hj⟩
    have hr : r=1 := by apply Fin.ext; change k%2=1; omega
    have hnext : finProdFinEquiv (j',(0 : Fin 2))=(⟨k+1,hk⟩ : Fin (m*2)) := by
      apply Fin.ext
      change 0+2*(k/2+1)=k+1
      have hh := Nat.mod_add_div k 2
      omega
    rw [← hindex,hr,← hnext,rimCycleOrder_odd,rimCycleOrder_even]
    have he : reflectionIndex A B b (!c)-
        (reflectionIndex A B b c-(u : ZMod m)*(j.val : ZMod m))=
        (u : ZMod m)*(j'.val : ZMod m) := by
      dsimp only [j']
      rw [Nat.cast_add,Nat.cast_one,hu]
      ring
    simpa only [he] using rim_adj_sr m A B b (!c)
      (reflectionIndex A B b c-(u : ZMod m)*(j.val : ZMod m))

theorem rimCycleOrder_first (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (C : ZMod m) (u : (ZMod m)ˣ) :
    rimCycleOrder m C u ⟨0,by omega⟩=DihedralGroup.r 0 := by
  have hi : finProdFinEquiv ((⟨0,by omega⟩ : Fin m),(0 : Fin 2))=
      (⟨0,by omega⟩ : Fin (m*2)) := by apply Fin.ext; rfl
  rw [← hi,rimCycleOrder_even]
  simp

theorem rimCycleOrder_second (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (C : ZMod m) (u : (ZMod m)ˣ) :
    rimCycleOrder m C u ⟨1,by omega⟩=DihedralGroup.sr C := by
  have hi : finProdFinEquiv ((⟨0,by omega⟩ : Fin m),(1 : Fin 2))=
      (⟨1,by omega⟩ : Fin (m*2)) := by apply Fin.ext; rfl
  rw [← hi,rimCycleOrder_odd]
  simp

theorem rimCycleOrder_wrap (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (A B : ZMod m) (b c : Bool) (u : (ZMod m)ˣ)
    (hu : (u : ZMod m)=reflectionIndex A B b (!c)-reflectionIndex A B b c) :
    (graph m A B).Adj
      (b,rimCycleOrder m (reflectionIndex A B b c) u ⟨m*2-1,by omega⟩)
      (b,rimCycleOrder m (reflectionIndex A B b c) u ⟨0,by omega⟩) := by
  have hi : finProdFinEquiv ((⟨m-1,by omega⟩ : Fin m),(1 : Fin 2))=
      (⟨m*2-1,by omega⟩ : Fin (m*2)) := by apply Fin.ext; change 1+2*(m-1)=m*2-1; omega
  rw [← hi,rimCycleOrder_odd,rimCycleOrder_first m hm]
  have hn : ((m-1 : ℕ) : ZMod m)+1=0 := by
    have hh : ((m-1+1 : ℕ) : ZMod m)=0 := by
      rw [Nat.sub_add_cancel (by omega),ZMod.natCast_self]
    simpa only [Nat.cast_add,Nat.cast_one] using hh
  have he : reflectionIndex A B b (!c)-
      (reflectionIndex A B b c-(u : ZMod m)*((m-1 : ℕ) : ZMod m))=0 := by
    calc
      _ = (u : ZMod m)*(((m-1 : ℕ) : ZMod m)+1) := by rw [hu]; ring
      _ = 0 := by rw [hn,mul_zero]
  simpa only [he] using rim_adj_sr m A B b (!c)
    (reflectionIndex A B b c-(u : ZMod m)*((m-1 : ℕ) : ZMod m))

noncomputable def rimCutOrder (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (A B : ZMod m) (hAB : IsUnit (B-A)) (b c : Bool) :
    Fin (m*2) ≃ DihedralGroup m :=
  cutCycleOrder (by omega) (rimCycleOrder m (reflectionIndex A B b c) (rimUnit m A B hAB b c))

theorem rimCutOrder_first (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (A B : ZMod m) (hAB : IsUnit (B-A)) (b c : Bool) :
    rimCutOrder m hm A B hAB b c ⟨0,by omega⟩=DihedralGroup.r 0 := by
  rw [rimCutOrder,cutCycleOrder_first]
  exact rimCycleOrder_first m hm _ _

theorem rimCutOrder_last (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (A B : ZMod m) (hAB : IsUnit (B-A)) (b c : Bool) :
    rimCutOrder m hm A B hAB b c ⟨m*2-1,by omega⟩=
      DihedralGroup.sr (reflectionIndex A B b c) := by
  rw [rimCutOrder,cutCycleOrder_last (by omega)]
  exact rimCycleOrder_second m hm _ _

theorem rimCutOrder_consecutive (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (A B : ZMod m) (hAB : IsUnit (B-A)) (b c : Bool)
    (k : ℕ) (hk : k+1 < m*2) :
    (graph m A B).Adj (b,rimCutOrder m hm A B hAB b c ⟨k,by omega⟩)
      (b,rimCutOrder m hm A B hAB b c ⟨k+1,hk⟩) := by
  let G := (graph m A B).comap (fun h : DihedralGroup m => (b,h))
  exact cutCycleOrder_consecutive G (by omega)
    (rimCycleOrder m (reflectionIndex A B b c) (rimUnit m A B hAB b c))
    (rimCycleOrder_consecutive m hm A B b c _ (rimUnit_val m A B hAB b c))
    (rimCycleOrder_wrap m hm A B b c _ (rimUnit_val m A B hAB b c)) k hk

#print axioms rimChart
#print axioms rimCycleOrder_consecutive
#print axioms rimCycleOrder_wrap
#print axioms rimCutOrder_consecutive
end GillibertFairTraversal.DihedralTwoCycle
