import HamiltonianPathPorts
import TruncationLowBlockAssembly

/-!
Verified construction choosing all LOW blocks from the actual base HP and certified
local path theorems. No block family or joining-port data is assumed.
Local invariant-weight hypotheses are still intermediate inputs; the final
arc-transitive theorem must derive them from its genuine action.
-/

namespace GillibertFairTraversal.TruncationLowFromBase

open SimpleGraph WeightedTruncationPorts HamiltonianPathPorts TruncationLowAssembly
open InvariantThresholds IntrinsicTwoValueGain

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj]

theorem exists_low_from_base_hamiltonian
    {d : ℕ} (hreg : ∀ v, H.degree v = d) (hd : 4 ≤ d)
    {a b : V} (p : H.Walk a b) (hp : p.IsHamiltonian)
    (w : Sym2 H.Dart → ℝ) (D R beta : ℝ) (hR : 0 ≤ R)
    (hbeta : ∀ a : H.Dart, w s(a,a.symm) = beta)
    (hrows : ∀ v, ∀ x : Fibre H v, rowWeight (fibreWeight H w v) x = D)
    (htrans : ∀ v, WeightTransitive (fibreWeight H w v))
    (hexhi : ∀ v, ∃ x y : Fibre H v, x ≠ y ∧ fibreWeight H w v s(x,y) = R)
    (hexlo : ∀ v, ∃ x y : Fibre H v, x ≠ y ∧ fibreWeight H w v s(x,y) = 0) :
    ∃ c e : H.Dart, ∃ P : (cliqueTruncation H).Walk c e,
      P.IsHamiltonian ∧
        ((Fintype.card V - 1 : ℕ) : ℝ) * beta + (Fintype.card V : ℝ) * D + 2 * R
          ≤ graphWalkWeight w P := by
  classical
  have hplen : 0 < p.length := hamiltonian_length_pos_of_degree H p hp (by rw [hreg]; omega)
  let vertices : Fin (p.length + 1) ≃ V :=
    (finCongr p.length_support.symm).trans hp.getVertEquiv
  have hchoose : ∀ i : Fin (p.length + 1),
      ∃ B : FullFibreBlock H (vertices i),
        (∀ hi : 0 < i.val, B.first = incoming H p i hi) ∧
        (∀ hi : i.val < p.length, B.last = outgoing H p ⟨i.val, hi⟩) ∧
        D ≤ graphWalkWeight w B.walk ∧
        (i.val = 0 ∨ i.val = p.length → D + R ≤ graphWalkWeight w B.walk) := by
    intro i
    by_cases hi₀ : i.val = 0
    · have hiout : i.val < p.length := by omega
      let r := outgoingPort H p i hiout
      obtain ⟨t, q, hq, hs, hw⟩ := exists_free_block H hreg hd w D R (vertices i)
        (hrows _) (htrans _) (hexhi _) (hexlo _) r
      let B : FullFibreBlock H (vertices i) := {
        first := t.val
        last := r.val
        walk := q.reverse
        isPath := (Walk.isPath_reverse_iff q).mpr hq
        support := fun x => by simpa only [Walk.support_reverse, List.mem_reverse] using hs x }
      have hw' : D + R ≤ graphWalkWeight w B.walk := by
        exact hw.trans_eq (graphWalkWeight_reverse w q).symm
      refine ⟨B, ?_, ?_, ?_, ?_⟩
      · intro hi
        omega
      · intro hi
        rfl
      · linarith
      · intro _
        exact hw'
    · have hipos : 0 < i.val := by omega
      by_cases hilast : i.val = p.length
      · let r := incomingPort H p i hipos
        obtain ⟨t, q, hq, hs, hw⟩ := exists_free_block H hreg hd w D R (vertices i)
          (hrows _) (htrans _) (hexhi _) (hexlo _) r
        let B : FullFibreBlock H (vertices i) := {
          first := r.val
          last := t.val
          walk := q
          isPath := hq
          support := hs }
        refine ⟨B, ?_, ?_, ?_, ?_⟩
        · intro hi
          rfl
        · intro hi
          omega
        · exact (le_add_of_nonneg_right hR).trans hw
        · intro _
          exact hw
      · have hiout : i.val < p.length := by omega
        let r := incomingPort H p i hipos
        let t := outgoingPort H p i hiout
        obtain ⟨q, hq, hs, hw⟩ := exists_full_block H hreg hd w D (vertices i)
          (hrows _) r t (interior_fibre_ports_ne H p hp i hipos hiout)
        let B : FullFibreBlock H (vertices i) := {
          first := r.val
          last := t.val
          walk := q
          isPath := hq
          support := hs }
        refine ⟨B, ?_, ?_, hw, ?_⟩
        · intro hi
          rfl
        · intro hi
          rfl
        · intro h
          exact (h.elim hi₀ hilast).elim
  let B := fun i => Classical.choose (hchoose i)
  have hB := fun i => Classical.choose_spec (hchoose i)
  have hlink : ∀ i : Fin ((p.length + 1) - 1),
      (B ⟨i.val, by omega⟩).last.symm = (B ⟨i.val + 1, by omega⟩).first := by
    intro i
    rw [(hB ⟨i.val, by omega⟩).2.1 (by change i.val < p.length; have := i.isLt; omega),
      (hB ⟨i.val + 1, by omega⟩).1 (by change 0 < i.val + 1; omega)]
    exact outgoing_symm_eq_incoming H p ⟨i.val, by omega⟩
  obtain ⟨c, e, P, hP, _, hweight⟩ := exists_low_of_full_blocks H (by omega) vertices B hlink
    w D R beta hbeta (fun i => (hB i).2.2.1)
    ((hB ⟨0, by omega⟩).2.2.2 (Or.inl rfl))
    ((hB ⟨p.length + 1 - 1, by omega⟩).2.2.2
      (Or.inr (by change p.length + 1 - 1 = p.length; omega)))
  have hcard : p.length + 1 = Fintype.card V := by
    have hc : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨a⟩
    rw [hp.length_eq]
    omega
  refine ⟨c, e, P, hP, ?_⟩
  simpa only [hcard] using hweight

end GillibertFairTraversal.TruncationLowFromBase

#print axioms GillibertFairTraversal.TruncationLowFromBase.exists_low_from_base_hamiltonian
