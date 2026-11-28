import FairCyclicVoltageOrders
import FairCyclicVoltageResidueStep
import FairCyclicVoltageIndexStep
import FairCyclicVoltageEnumerationWalk

namespace GillibertFairTraversal.CyclicVoltage
open SimpleGraph

/- SOURCE ONLY: actual consecutive edges and actual LOW Hamiltonian
walk. No LOW path, product graph or scalar cover counts are premises. -/
theorem lowVertexOrder_consecutive {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) (p : ℕ) [NeZero p] (hp : 3 ≤ p)
    (α : V → V → ZMod p)
    (hα : ∀ u v, H.Adj u v → α v u = -α u v)
    {u v : V} (q : H.Walk u v) (hq : q.IsHamiltonian) (phase : ZMod p)
    (k : ℕ) (hk : k+1 < q.support.length*p) :
    (bundle H p α hα).Adj
      (lowVertexOrder α q hq phase ⟨k,by omega⟩)
      (lowVertexOrder α q hq phase ⟨k+1,hk⟩) := by
  have hp0 : 0 < p := by omega
  let i : Fin q.support.length :=
    ⟨k/p,quotient_lt_of_index_lt k q.support.length p hp0 (by omega)⟩
  let r : Fin p := ⟨k%p,Nat.mod_lt k hp0⟩
  have hindex : finProdFinEquiv (i,r)=(⟨k,by omega⟩ : Fin (q.support.length*p)) := by
    apply Fin.ext
    exact Nat.mod_add_div k p
  have hleft := lowVertexOrder_apply α q hq phase i r
  rw [hindex] at hleft
  rcases successor_quotient_remainder k p (by omega) with
    ⟨hinside,hdiv,hrem⟩ | ⟨hlast,hdiv,hrem⟩
  · let r' : Fin p := ⟨r.val+1,hinside⟩
    have hnext : finProdFinEquiv (i,r')=(⟨k+1,hk⟩ : Fin (q.support.length*p)) := by
      apply Fin.ext
      change (k%p+1)+p*(k/p)=k+1
      have hh := Nat.mod_add_div k p
      omega
    have hright := lowVertexOrder_apply α q hq phase i r'
    rw [hnext] at hright
    rw [hleft,hright]
    have hphase : pathPhase α q i.val+(phase-(i.val : ZMod p)+ZMod.finEquiv p r')=
        (pathPhase α q i.val+(phase-(i.val : ZMod p)+ZMod.finEquiv p r))+1 := by
      rw [residue_successor_no_wrap p hp r hinside]
      abel
    rw [hphase]
    exact vertical_edge_of_three_le H p α hα hp _ _
  · have hi' : k/p+1 < q.support.length := by
      rw [← hdiv]
      exact quotient_lt_of_index_lt (k+1) q.support.length p hp0 hk
    let i' : Fin q.support.length := ⟨i.val+1,hi'⟩
    let r' : Fin p := ⟨0,hp0⟩
    have hnext : finProdFinEquiv (i',r')=(⟨k+1,hk⟩ : Fin (q.support.length*p)) := by
      apply Fin.ext
      change 0+p*(k/p+1)=k+1
      rw [zero_add,Nat.mul_add,Nat.mul_one]
      have hh := Nat.mod_add_div k p
      omega
    have hright := lowVertexOrder_apply α q hq phase i' r'
    rw [hnext] at hright
    rw [hleft,hright]
    have hirun : i.val < q.length := by
      have hh := hi'
      rw [Walk.length_support] at hh
      change k/p < q.length
      omega
    have hrval : ZMod.finEquiv p r = -1 := residue_last_eq_neg_one p hp r hlast
    have hrzero : ZMod.finEquiv p r'=0 := by
      rw [residue_fin_eq_natCast]
      simp only [r',Nat.cast_zero]
    have hc : pathPhase α q i.val+(phase-(i.val : ZMod p)+ZMod.finEquiv p r)=
        pathPhase α q i.val+(phase-((i.val+1 : ℕ) : ZMod p)) := by
      rw [hrval,Nat.cast_add,Nat.cast_one]
      abel
    have hn : pathPhase α q i'.val+(phase-(i'.val : ZMod p)+ZMod.finEquiv p r')=
        pathPhase α q (i.val+1)+(phase-((i.val+1 : ℕ) : ZMod p)) := by
      rw [hrzero,add_zero]
    rw [hc,hn]
    exact lifted_horizontal_edge H p α hα q i.val hirun _

noncomputable def lowLift {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) (p : ℕ) [NeZero p] (hp : 3 ≤ p)
    (α : V → V → ZMod p)
    (hα : ∀ u v, H.Adj u v → α v u = -α u v)
    {u v : V} (q : H.Walk u v) (hq : q.IsHamiltonian) (phase : ZMod p) :
    Σ a : V × ZMod p, Σ b : V × ZMod p, (bundle H p α hα).Walk a b :=
  enumerationWalk (bundle H p α hα)
    (Nat.mul_pos (by simp [Walk.length_support]) (by omega))
    (lowVertexOrder α q hq phase)
    (lowVertexOrder_consecutive H p hp α hα q hq phase)

theorem lowLift_isHamiltonian {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) (p : ℕ) [NeZero p] (hp : 3 ≤ p)
    (α : V → V → ZMod p)
    (hα : ∀ u v, H.Adj u v → α v u = -α u v)
    {u v : V} (q : H.Walk u v) (hq : q.IsHamiltonian) (phase : ZMod p) :
    (lowLift H p hp α hα q hq phase).2.2.IsHamiltonian :=
  enumerationWalk_isHamiltonian (bundle H p α hα) _ _ _

#print axioms lowVertexOrder_consecutive
#print axioms lowLift_isHamiltonian
end GillibertFairTraversal.CyclicVoltage
