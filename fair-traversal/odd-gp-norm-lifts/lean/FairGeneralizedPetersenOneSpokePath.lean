import FairGeneralizedPetersenRimEdges
import FairCyclicVoltageEnumerationCounts
import FairCyclicVoltageIndexStep
import Mathlib.Logic.Equiv.Fin.Basic

/-! SOURCE ONLY, not yet checked. Constructed LOW for any ring length
n>=3 and unit inner step. This is not an application of the even-ring
model to an odd parameter. All adjacency uses the actual generic graph. -/
namespace GillibertFairTraversal.GeneralizedPetersen
open SimpleGraph
open CyclicVoltage

def lowSideCode : Fin 2 ≃ Bool where
  toFun i := decide (i.val=1)
  invFun b := if b then 1 else 0
  left_inv i := by fin_cases i <;> rfl
  right_inv b := by cases b <;> rfl

def innerAffineEquiv (n : ℕ) (u : (ZMod (n))ˣ) :
    ZMod (n) ≃ ZMod (n) where
  toFun x := ((n-1 : ℕ) : ZMod (n))+(u : ZMod (n))*x
  invFun x := ((u⁻¹ : (ZMod (n))ˣ) : ZMod (n))*
    (x-((n-1 : ℕ) : ZMod (n)))
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]

def lowLayerShear (n : ℕ) (u : (ZMod (n))ˣ) :
    (Bool × ZMod (n)) ≃ (Bool × ZMod (n)) where
  toFun x := (x.1,if x.1 then innerAffineEquiv n u x.2 else x.2)
  invFun x := (x.1,if x.1 then (innerAffineEquiv n u).symm x.2 else x.2)
  left_inv x := by rcases x with ⟨s,t⟩; cases s <;> simp
  right_inv x := by rcases x with ⟨s,t⟩; cases s <;> simp

def lowBlockIndex (n : ℕ) (s : Fin 2) (i : Fin (n)) : Fin (n*2) :=
  finCongr (by omega : 2*(n)=n*2) (finProdFinEquiv (s,i))

def oneSpokeVertexOrder (n : ℕ) [NeZero (n)] (u : (ZMod (n))ˣ) :
    Fin (n*2) ≃ Bool × ZMod (n) :=
  (finCongr (by omega : n*2=2*(n))).trans
    ((finProdFinEquiv.symm : Fin (2*(n)) ≃ Fin 2 × Fin (n)).trans
      ((Equiv.prodCongr lowSideCode (ZMod.finEquiv (n)).toEquiv).trans
        (lowLayerShear n u)))

theorem oneSpokeVertexOrder_apply (n : ℕ) [NeZero (n)]
    (u : (ZMod (n))ˣ) (s : Fin 2) (i : Fin (n)) :
    oneSpokeVertexOrder n u (lowBlockIndex n s i)=
      (lowSideCode s,if lowSideCode s then
        ((n-1 : ℕ) : ZMod (n))+(u : ZMod (n))*(i.val : ZMod (n))
        else (i.val : ZMod (n))) := by
  simp only [oneSpokeVertexOrder,lowBlockIndex,Equiv.trans_apply]
  have hi : finCongr (by omega : n*2=2*(n))
      (finCongr (by omega : 2*(n)=n*2) (finProdFinEquiv (s,i)))=
        finProdFinEquiv (s,i) := by apply Fin.ext; rfl
  rw [hi,Equiv.symm_apply_apply]
  change (lowLayerShear n u) (lowSideCode s,ZMod.finEquiv (n) i)=_
  rw [residue_fin_eq_natCast]
  rfl

theorem oneSpokeVertexOrder_consecutive (n k : ℕ) [NeZero (n)]
    (hn : 3 ≤ n) (u : (ZMod (n))ˣ) (hu : (u : ZMod (n))=(k : ZMod (n)))
    (t : ℕ) (ht : t+1 < n*2) :
    (graph n k).Adj (oneSpokeVertexOrder n u ⟨t,by omega⟩)
      (oneSpokeVertexOrder n u ⟨t+1,ht⟩) := by
  let s : Fin 2 := ⟨t/n,quotient_lt_of_index_lt t 2 n (by omega) (by omega)⟩
  let i : Fin (n) := ⟨t%n,Nat.mod_lt t (by omega)⟩
  have hindex : lowBlockIndex n s i=(⟨t,by omega⟩ : Fin (n*2)) := by
    apply Fin.ext
    exact Nat.mod_add_div t n
  rcases successor_quotient_remainder t n (by omega) with
    ⟨hinside,hdiv,hrem⟩ | ⟨hlast,hdiv,hrem⟩
  · let i' : Fin (n) := ⟨i.val+1,hinside⟩
    have hnext : lowBlockIndex n s i'=(⟨t+1,ht⟩ : Fin (n*2)) := by
      apply Fin.ext
      change (t%n+1)+n*(t/n)=t+1
      have hh := Nat.mod_add_div t n
      omega
    rw [← hindex,← hnext,oneSpokeVertexOrder_apply,oneSpokeVertexOrder_apply]
    cases hside : lowSideCode s
    · change (graph n k).Adj (false,(i.val : ZMod (n)))
        (false,(i'.val : ZMod (n)))
      simpa [i',Nat.cast_add] using
        outer_adj n k hn (i.val : ZMod (n))
    · change (graph n k).Adj
        (true,((n-1 : ℕ) : ZMod (n))+(u : ZMod (n))*(i.val : ZMod (n)))
        (true,((n-1 : ℕ) : ZMod (n))+(u : ZMod (n))*(i'.val : ZMod (n)))
      have hk : (k : ZMod (n)) ≠ 0 := by
        intro hzero
        have hunitzero : (u : ZMod (n))=0 := hu.trans hzero
        have h10 : (1 : ZMod (n))=0 := by
          calc
            1 = ((u⁻¹ : (ZMod (n))ˣ) : ZMod (n))*(u : ZMod (n)) := by simp
            _ = 0 := by rw [hunitzero,mul_zero]
        exact cyclic_one_ne_zero (n) (by omega) h10
      have hphase : ((n-1 : ℕ) : ZMod (n))+
          (u : ZMod (n))*(i'.val : ZMod (n))=
          (((n-1 : ℕ) : ZMod (n))+(u : ZMod (n))*(i.val : ZMod (n)))+
            (k : ZMod (n)) := by
        dsimp only [i']
        rw [Nat.cast_add,Nat.cast_one,← hu]
        ring
      simpa only [hphase] using
        inner_adj n k hk (((n-1 : ℕ) : ZMod (n))+(u : ZMod (n))*(i.val : ZMod (n)))
  · have hs' : t/n+1<2 := by
      rw [← hdiv]
      exact quotient_lt_of_index_lt (t+1) 2 n (by omega) (by omega)
    have hquo : t/n=0 :=
      Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ hs'))
    have hs0 : s=(0 : Fin 2) := by apply Fin.ext; exact hquo
    have hiLast : i.val=n-1 := by
      change t%n=n-1
      omega
    have hboundary : t+1=n := by
      have hh := Nat.mod_add_div t n
      rw [hquo,Nat.mul_zero,Nat.add_zero] at hh
      omega
    have hnext : lowBlockIndex n (1 : Fin 2) (0 : Fin (n))=
        (⟨t+1,ht⟩ : Fin (n*2)) := by
      apply Fin.ext
      change 0+(n)*1=t+1
      simp only [zero_add,Nat.mul_one]
      exact hboundary.symm
    rw [← hindex,hs0,← hnext,oneSpokeVertexOrder_apply,oneSpokeVertexOrder_apply]
    simpa [lowSideCode,hiLast] using spoke_adj n k (((n-1 : ℕ) : ZMod (n)))

noncomputable def oneSpokePath (n k : ℕ) [NeZero (n)] (hn : 3 ≤ n)
    (u : (ZMod (n))ˣ) (hu : (u : ZMod (n))=(k : ZMod (n))) :
    Σ a : Bool × ZMod (n),Σ b : Bool × ZMod (n),(graph n k).Walk a b :=
  enumerationWalk (graph n k) (by omega : 0 < n*2) (oneSpokeVertexOrder n u)
    (oneSpokeVertexOrder_consecutive n k hn u hu)

theorem oneSpokePath_isHamiltonian (n k : ℕ) [NeZero (n)] (hn : 3 ≤ n)
    (u : (ZMod (n))ˣ) (hu : (u : ZMod (n))=(k : ZMod (n))) :
    (oneSpokePath n k hn u hu).2.2.IsHamiltonian :=
  enumerationWalk_isHamiltonian (graph n k) _ _ _

theorem oneSpokeVertexOrder_layer (n : ℕ) [NeZero (n)] (hn : 3 ≤ n)
    (u : (ZMod (n))ˣ) (t : Fin (n*2)) :
    (oneSpokeVertexOrder n u t).1=decide (n ≤ t.val) := by
  classical
  have hnpos : 0 < n := by omega
  let s : Fin 2 := ⟨t.val/n,quotient_lt_of_index_lt t.val 2 n hnpos (by have := t.isLt; omega)⟩
  let i : Fin (n) := ⟨t.val%n,Nat.mod_lt t.val hnpos⟩
  have hindex : lowBlockIndex n s i=t := by
    apply Fin.ext
    exact Nat.mod_add_div t.val n
  have hleft := congrArg Prod.fst (oneSpokeVertexOrder_apply n u s i)
  rw [hindex] at hleft
  rw [hleft]
  change decide (s.val=1)=decide (n ≤ t.val)
  have hq := s.isLt
  change t.val/n<2 at hq
  have hdiv : 1 ≤ t.val/n ↔ n ≤ t.val := by
    simpa only [one_mul] using (Nat.le_div_iff_mul_le hnpos : 1 ≤ t.val/n ↔ 1*n ≤ t.val)
  have hiff : s.val=1 ↔ n ≤ t.val := by
    change t.val/n=1 ↔ n ≤ t.val
    omega
  by_cases hs : s.val=1
  · have ht := hiff.mp hs
    simp [hs,ht]
  · have ht : ¬(n ≤ t.val) := fun ht => hs (hiff.mpr ht)
    simp [hs,ht]

theorem sym2_spoke_projection_iff (n : ℕ) (x y : Bool × ZMod (n)) :
    (s(x,y)).map Prod.fst=s(false,true) ↔ x.1≠y.1 := by
  rcases x with ⟨s,x⟩
  rcases y with ⟨t,y⟩
  cases s <;> cases t <;> simp

theorem oneSpokeVertexOrder_spoke_step_iff (n : ℕ) [NeZero (n)]
    (hn : 3 ≤ n) (u : (ZMod (n))ˣ) (t : ℕ) (ht : t+1 < n*2) :
    (s(oneSpokeVertexOrder n u ⟨t,by omega⟩,
      oneSpokeVertexOrder n u ⟨t+1,ht⟩)).map Prod.fst=s(false,true) ↔ t+1=n := by
  rw [sym2_spoke_projection_iff,oneSpokeVertexOrder_layer n hn,
    oneSpokeVertexOrder_layer n hn]
  by_cases h0 : n ≤ t <;> by_cases h1 : n ≤ t+1 <;>
    simp [h0,h1] <;> omega

theorem oneSpokePath_spoke_count (n k : ℕ) [NeZero (n)] (hn : 3 ≤ n)
    (u : (ZMod (n))ˣ) (hu : (u : ZMod (n))=(k : ZMod (n))) :
    (((oneSpokePath n k hn u hu).2.2.edges.toFinset).filter
      fun e => e.map Prod.fst=s(false,true)).card=1 := by
  classical
  rw [show (((oneSpokePath n k hn u hu).2.2.edges.toFinset).filter
      fun e => e.map Prod.fst=s(false,true)).card=
      (Finset.univ.filter fun i : Fin (n*2-1) =>
        (consecutiveEdge (oneSpokeVertexOrder n u) i).map Prod.fst=s(false,true)).card from
        enumerationWalk_filtered_edge_count (graph n k) _ _ _ _]
  let j : Fin (n*2-1) := ⟨n-1,by omega⟩
  have hset : (Finset.univ.filter fun i : Fin (n*2-1) =>
      (consecutiveEdge (oneSpokeVertexOrder n u) i).map Prod.fst=s(false,true))={j} := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    rw [show (consecutiveEdge (oneSpokeVertexOrder n u) i).map Prod.fst=s(false,true) ↔
        i.val+1=n from oneSpokeVertexOrder_spoke_step_iff n hn u i.val (by omega)]
    constructor
    · intro h
      apply Fin.ext
      change i.val=n-1
      omega
    · intro h
      subst i
      dsimp [j]
      omega
  rw [hset,Finset.card_singleton]

theorem exists_one_spoke_hamiltonian_path (n k : ℕ) (hn : 3 ≤ n)
    (hk : IsUnit (k : ZMod (n))) :
    ∃ (a b : Bool × ZMod (n)) (q : (graph n k).Walk a b),q.IsHamiltonian ∧
      (q.edges.toFinset.filter fun e => e.map Prod.fst=s(false,true)).card=1 := by
  classical
  have : NeZero (n) := ⟨by omega⟩
  obtain ⟨u,hu⟩ := hk
  let q := oneSpokePath n k hn u hu
  exact ⟨q.1,q.2.1,q.2.2,oneSpokePath_isHamiltonian n k hn u hu,
    oneSpokePath_spoke_count n k hn u hu⟩

#print axioms innerAffineEquiv
#print axioms oneSpokeVertexOrder_consecutive
#print axioms oneSpokePath_isHamiltonian
#print axioms oneSpokePath_spoke_count
#print axioms exists_one_spoke_hamiltonian_path
end GillibertFairTraversal.GeneralizedPetersen
