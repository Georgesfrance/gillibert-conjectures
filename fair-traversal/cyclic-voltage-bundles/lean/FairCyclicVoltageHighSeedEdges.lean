import FairCyclicVoltageHighLift
import FairCyclicVoltageEnumerationEdges

namespace GillibertFairTraversal.CyclicVoltage
open SimpleGraph

/- SOURCE ONLY: real HIGH matching-edge membership, derived from its
actual order. This is stronger than a supplied count or a scalar bound. -/
theorem highLift_contains_row_edge {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) (p : ℕ) [NeZero p] (hp : 3 ≤ p)
    (α : V → V → ZMod p)
    (hα : ∀ u v, H.Adj u v → α v u = -α u v)
    {u v : V} (q : H.Walk u v) (hq : q.IsHamiltonian)
    (hn : 2 ≤ q.support.length) (r : Fin p)
    (i i' : Fin q.support.length) (hi : i'.val=i.val+1) :
    s(highVertexOrder α q hq (finProdFinEquiv (r,i)),
      highVertexOrder α q hq (finProdFinEquiv (r,i'))) ∈
        (highLift H p hp α hα q hq hn).2.2.edges := by
  let n := q.support.length
  let k := (finProdFinEquiv (r,i)).val
  have hstep : (finProdFinEquiv (r,i')).val=k+1 := by
    change i'.val+n*r.val=i.val+n*r.val+1
    omega
  have hk : k+1 < p*n := by
    rw [← hstep]
    exact (finProdFinEquiv (r,i')).isLt
  have hfirst : (⟨k,by omega⟩ : Fin (p*n))=finProdFinEquiv (r,i) := Fin.ext rfl
  have hnext : (⟨k+1,hk⟩ : Fin (p*n))=finProdFinEquiv (r,i') :=
    Fin.ext hstep.symm
  apply (enumerationWalk_mk_mem_edges_iff (bundle H p α hα)
    (Nat.mul_pos (by omega) (by omega)) (highVertexOrder α q hq)
    (highVertexOrder_consecutive H p hp α hα q hq hn) _ _).mpr
  refine ⟨k,hk,?_⟩
  rw [hfirst,hnext]

theorem highLift_contains_every_matching_edge_over_path_step
    {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) (p : ℕ) [NeZero p] (hp : 3 ≤ p)
    (α : V → V → ZMod p)
    (hα : ∀ u v, H.Adj u v → α v u = -α u v)
    {u v : V} (q : H.Walk u v) (hq : q.IsHamiltonian)
    (hn : 2 ≤ q.support.length) (j : Fin (q.support.length-1)) (r : Fin p) :
    s((q.getVert j.val,pathPhase α q j.val+ZMod.finEquiv p r),
      (q.getVert (j.val+1),pathPhase α q (j.val+1)+ZMod.finEquiv p r)) ∈
        (highLift H p hp α hα q hq hn).2.2.edges := by
  let i : Fin q.support.length := ⟨j.val,by omega⟩
  let i' : Fin q.support.length := ⟨j.val+1,by omega⟩
  by_cases heven : r.val%2=0
  · have hm := highLift_contains_row_edge H p hp α hα q hq hn r i i' rfl
    simpa only [highVertexOrder_apply,if_pos heven] using hm
  · have hrev : (Fin.rev i).val=(Fin.rev i').val+1 := by
      simp only [Fin.val_rev]
      dsimp [i,i']
      omega
    have hm := highLift_contains_row_edge H p hp α hα q hq hn r
      (Fin.rev i') (Fin.rev i) hrev
    simp only [highVertexOrder_apply,if_neg heven,Fin.rev_rev] at hm
    rw [Sym2.eq_swap] at hm
    exact hm

theorem highLift_contains_sheet_join {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) (p : ℕ) [NeZero p] (hp : 3 ≤ p)
    (α : V → V → ZMod p)
    (hα : ∀ u v, H.Adj u v → α v u = -α u v)
    {u v : V} (q : H.Walk u v) (hq : q.IsHamiltonian)
    (hn : 2 ≤ q.support.length) (r : Fin (p-1)) :
    let n := q.support.length
    let r0 : Fin p := ⟨r.val,by omega⟩
    let r1 : Fin p := ⟨r.val+1,by omega⟩
    let last : Fin n := ⟨n-1,by omega⟩
    let first : Fin n := ⟨0,by omega⟩
    s(highVertexOrder α q hq (finProdFinEquiv (r0,last)),
      highVertexOrder α q hq (finProdFinEquiv (r1,first))) ∈
        (highLift H p hp α hα q hq hn).2.2.edges := by
  let n := q.support.length
  let r0 : Fin p := ⟨r.val,by omega⟩
  let r1 : Fin p := ⟨r.val+1,by omega⟩
  let last : Fin n := ⟨n-1,by omega⟩
  let first : Fin n := ⟨0,by omega⟩
  let k := (finProdFinEquiv (r0,last)).val
  have hstep : (finProdFinEquiv (r1,first)).val=k+1 := by
    change 0+n*(r.val+1)=(n-1+n*r.val)+1
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hk : k+1 < p*n := by
    rw [← hstep]
    exact (finProdFinEquiv (r1,first)).isLt
  have hfirst : (⟨k,by omega⟩ : Fin (p*n))=finProdFinEquiv (r0,last) := Fin.ext rfl
  have hnext : (⟨k+1,hk⟩ : Fin (p*n))=finProdFinEquiv (r1,first) := Fin.ext hstep.symm
  apply (enumerationWalk_mk_mem_edges_iff (bundle H p α hα)
    (Nat.mul_pos (by omega) (by omega)) (highVertexOrder α q hq)
    (highVertexOrder_consecutive H p hp α hα q hq hn) _ _).mpr
  refine ⟨k,hk,?_⟩
  rw [hfirst,hnext]

#print axioms highLift_contains_row_edge
#print axioms highLift_contains_every_matching_edge_over_path_step
#print axioms highLift_contains_sheet_join

end GillibertFairTraversal.CyclicVoltage
