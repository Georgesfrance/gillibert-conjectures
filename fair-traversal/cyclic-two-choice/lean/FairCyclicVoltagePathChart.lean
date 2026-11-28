import FairCyclicVoltageGraph
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace GillibertFairTraversal.CyclicVoltage
open SimpleGraph
open scoped BigOperators

def pathPhase {V : Type*} {H : SimpleGraph V} {p : ℕ}
    (α : V → V → ZMod p) {u v : V} (q : H.Walk u v) (j : ℕ) : ZMod p :=
  ∑ i ∈ Finset.range j, α (q.getVert i) (q.getVert (i+1))

theorem pathPhase_zero {V : Type*} {H : SimpleGraph V} {p : ℕ}
    (α : V → V → ZMod p) {u v : V} (q : H.Walk u v) : pathPhase α q 0=0 := by
  simp [pathPhase]

theorem pathPhase_succ {V : Type*} {H : SimpleGraph V} {p : ℕ}
    (α : V → V → ZMod p) {u v : V} (q : H.Walk u v) (j : ℕ) :
    pathPhase α q (j+1)=pathPhase α q j+α (q.getVert j) (q.getVert (j+1)) := by
  exact Finset.sum_range_succ _ j

def phaseShear {I : Type*} {p : ℕ} (offset : I → ZMod p) :
    (I × ZMod p) ≃ (I × ZMod p) where
  toFun x := (x.1,offset x.1+x.2)
  invFun x := (x.1,x.2-offset x.1)
  left_inv x := by
    apply Prod.ext
    · rfl
    · change (offset x.1+x.2)-offset x.1=x.2
      abel
  right_inv x := by
    apply Prod.ext
    · rfl
    · change offset x.1+(x.2-offset x.1)=x.2
      abel

/-- A TRUE bijection trivializes voltages only along the supplied actual
Hamiltonian base walk. No product decomposition of the full graph is assumed. -/
noncomputable def pathCoordinates {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {p : ℕ} (α : V → V → ZMod p)
    {u v : V} (q : H.Walk u v) (hq : q.IsHamiltonian) :
    (Fin q.support.length × ZMod p) ≃ (V × ZMod p) :=
  (phaseShear (fun i : Fin q.support.length => pathPhase α q i.val)).trans
    (Equiv.prodCongr hq.getVertEquiv (Equiv.refl _))

theorem pathCoordinates_apply {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {p : ℕ} (α : V → V → ZMod p)
    {u v : V} (q : H.Walk u v) (hq : q.IsHamiltonian)
    (i : Fin q.support.length) (s : ZMod p) :
    pathCoordinates α q hq (i,s)=(q.getVert i.val,pathPhase α q i.val+s) := rfl

theorem lifted_horizontal_edge {V : Type*} (H : SimpleGraph V) (p : ℕ)
    (α : V → V → ZMod p)
    (hα : ∀ u v, H.Adj u v → α v u = -α u v)
    {u v : V} (q : H.Walk u v) (j : ℕ) (hj : j < q.length) (s : ZMod p) :
    (bundle H p α hα).Adj
      (q.getVert j,pathPhase α q j+s)
      (q.getVert (j+1),pathPhase α q (j+1)+s) := by
  have heq : pathPhase α q (j+1)+s=
      (pathPhase α q j+s)+α (q.getVert j) (q.getVert (j+1)) := by
    rw [pathPhase_succ]
    abel
  rw [heq]
  exact external_edge H p α hα (q.adj_getVert_succ hj) _

#print axioms pathCoordinates
#print axioms pathCoordinates_apply
#print axioms lifted_horizontal_edge
end GillibertFairTraversal.CyclicVoltage
