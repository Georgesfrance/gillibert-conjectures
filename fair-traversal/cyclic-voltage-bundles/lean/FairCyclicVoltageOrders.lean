import FairCyclicVoltagePathChart
import Mathlib.Logic.Equiv.Fin.Basic

namespace GillibertFairTraversal.CyclicVoltage

/- Source-only explicit orders. These are actual bijections of ALL
vertices, not assumed Hamiltonian paths. Consecutive adjacency is the
next proof obligation before Walk.ofSupport is applied. -/

def lowOrder (n p : ℕ) [NeZero p] (phase : ZMod p) :
    Fin (n*p) ≃ (Fin n × ZMod p) :=
  (finProdFinEquiv.symm : Fin (n*p) ≃ Fin n × Fin p) |>.trans
    (Equiv.prodCongr (Equiv.refl _) (ZMod.finEquiv p).toEquiv) |>.trans
    (phaseShear (fun i : Fin n => phase-(i.val : ZMod p)))

theorem lowOrder_apply (n p : ℕ) [NeZero p] (phase : ZMod p)
    (i : Fin n) (r : Fin p) :
    lowOrder n p phase (finProdFinEquiv (i,r))=
      (i,phase-(i.val : ZMod p)+(ZMod.finEquiv p r)) := by
  simp [lowOrder,phaseShear]

def highColumnFlip (n p : ℕ) : (Fin p × Fin n) ≃ (Fin p × Fin n) where
  toFun x := (x.1,if x.1.val%2=0 then x.2 else Fin.rev x.2)
  invFun x := (x.1,if x.1.val%2=0 then x.2 else Fin.rev x.2)
  left_inv x := by
    rcases x with ⟨r,i⟩
    by_cases h : r.val%2=0 <;> simp [h]
  right_inv x := by
    rcases x with ⟨r,i⟩
    by_cases h : r.val%2=0 <;> simp [h]

def highOrder (n p : ℕ) [NeZero p] : Fin (p*n) ≃ (Fin n × ZMod p) :=
  (finProdFinEquiv.symm : Fin (p*n) ≃ Fin p × Fin n) |>.trans
    (highColumnFlip n p) |>.trans
    (Equiv.prodCongr (ZMod.finEquiv p).toEquiv (Equiv.refl _)) |>.trans
    (Equiv.prodComm _ _)

theorem highOrder_apply (n p : ℕ) [NeZero p] (r : Fin p) (i : Fin n) :
    highOrder n p (finProdFinEquiv (r,i))=
      (if r.val%2=0 then i else Fin.rev i,ZMod.finEquiv p r) := by
  simp [highOrder,highColumnFlip]

/-- These compose the explicit orders with the TRUE voltage chart of
the given actual Hamiltonian base path. No global product graph is used. -/
noncomputable def lowVertexOrder {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {p : ℕ} [NeZero p]
    (α : V → V → ZMod p) {u v : V} (q : H.Walk u v)
    (hq : q.IsHamiltonian) (phase : ZMod p) :
    Fin (q.support.length*p) ≃ (V × ZMod p) :=
  (lowOrder q.support.length p phase).trans (pathCoordinates α q hq)

noncomputable def highVertexOrder {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {p : ℕ} [NeZero p]
    (α : V → V → ZMod p) {u v : V} (q : H.Walk u v)
    (hq : q.IsHamiltonian) :
    Fin (p*q.support.length) ≃ (V × ZMod p) :=
  (highOrder q.support.length p).trans (pathCoordinates α q hq)

theorem lowVertexOrder_apply {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {p : ℕ} [NeZero p]
    (α : V → V → ZMod p) {u v : V} (q : H.Walk u v)
    (hq : q.IsHamiltonian) (phase : ZMod p)
    (i : Fin q.support.length) (r : Fin p) :
    lowVertexOrder α q hq phase (finProdFinEquiv (i,r))=
      (q.getVert i.val,pathPhase α q i.val+
        (phase-(i.val : ZMod p)+ZMod.finEquiv p r)) := by
  change pathCoordinates α q hq (lowOrder q.support.length p phase
    (finProdFinEquiv (i,r)))=_
  rw [lowOrder_apply,pathCoordinates_apply]

theorem highVertexOrder_apply {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {p : ℕ} [NeZero p]
    (α : V → V → ZMod p) {u v : V} (q : H.Walk u v)
    (hq : q.IsHamiltonian) (r : Fin p) (i : Fin q.support.length) :
    highVertexOrder α q hq (finProdFinEquiv (r,i))=
      (q.getVert (if r.val%2=0 then i else Fin.rev i).val,
        pathPhase α q (if r.val%2=0 then i else Fin.rev i).val+ZMod.finEquiv p r) := by
  change pathCoordinates α q hq (highOrder q.support.length p
    (finProdFinEquiv (r,i)))=_
  rw [highOrder_apply,pathCoordinates_apply]

#print axioms lowVertexOrder
#print axioms highVertexOrder
#print axioms lowVertexOrder_apply
#print axioms highVertexOrder_apply

end GillibertFairTraversal.CyclicVoltage
