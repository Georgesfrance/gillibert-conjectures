import FairCyclicVoltagePathChart
import Mathlib.Data.List.ChainOfFn
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup

namespace GillibertFairTraversal.CyclicVoltage
open SimpleGraph

/- Source-only construction tool. A consecutive-adjacency proof will be
DERIVED for lowVertexOrder/highVertexOrder; no HP is assumed here. -/
noncomputable def enumerationWalk {W : Type*} [DecidableEq W]
    (K : SimpleGraph W) {N : ℕ} (hN : 0 < N) (e : Fin N ≃ W)
    (hadj : ∀ (i : ℕ) (hi : i+1 < N),
      K.Adj (e ⟨i,by omega⟩) (e ⟨i+1,hi⟩)) :
    Σ a : W, Σ b : W, K.Walk a b := by
  let l := List.ofFn e
  have hne : l ≠ [] := by
    intro h
    have hh := congrArg List.length h
    simp only [l,List.length_ofFn,List.length_nil] at hh
    omega
  have hc : l.IsChain K.Adj := List.isChain_ofFn.mpr hadj
  exact ⟨l.head hne,l.getLast hne,Walk.ofSupport l hne hc⟩

theorem enumerationWalk_support {W : Type*} [DecidableEq W]
    (K : SimpleGraph W) {N : ℕ} (hN : 0 < N) (e : Fin N ≃ W)
    (hadj : ∀ (i : ℕ) (hi : i+1 < N),
      K.Adj (e ⟨i,by omega⟩) (e ⟨i+1,hi⟩)) :
    (enumerationWalk K hN e hadj).2.2.support=List.ofFn e := by
  simp [enumerationWalk,Walk.support_ofSupport]

theorem enumerationWalk_isHamiltonian {W : Type*} [DecidableEq W]
    (K : SimpleGraph W) {N : ℕ} (hN : 0 < N) (e : Fin N ≃ W)
    (hadj : ∀ (i : ℕ) (hi : i+1 < N),
      K.Adj (e ⟨i,by omega⟩) (e ⟨i+1,hi⟩)) :
    (enumerationWalk K hN e hadj).2.2.IsHamiltonian := by
  intro v
  rw [enumerationWalk_support]
  apply List.count_eq_one_of_mem (List.nodup_ofFn.mpr e.injective)
  exact List.mem_ofFn.mpr ⟨e.symm v,e.apply_symm_apply v⟩

#print axioms enumerationWalk_support
#print axioms enumerationWalk_isHamiltonian
end GillibertFairTraversal.CyclicVoltage
