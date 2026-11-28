import TruncationLowBlockAssembly
import HamiltonianPathPorts

/-! Verified lifting of an actual Hamiltonian path of the base into a
Hamiltonian path of its clique truncation. No symmetry is required.
This supplies the missing bridge to the older cubic Fair theorem. -/

namespace GillibertFairTraversal.TruncationTraceabilityLift

open SimpleGraph WeightedTruncationPorts HamiltonianPathPorts TruncationLowAssembly
open ArbitraryPortWeightedPaths IntrinsicTwoValueGain CompleteHeavyPath

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj]

private theorem fixed_fibre_path {d : ℕ} (hreg : ∀ v, H.degree v = d) (hd : 3 ≤ d)
    (v : V) (r t : Fibre H v) (hrt : r ≠ t) :
    ∃ q : (cliqueTruncation H).Walk r.val t.val,
      q.IsPath ∧ ∀ x : H.Dart, x ∈ q.support ↔ x.fst = v := by
  obtain ⟨q,hq,_⟩ := exists_fixed_endpoint_path_ge_row
    (fun _ : Sym2 (Fibre H v) => (0 : ℝ)) 0
    (by intro x; simp [rowWeight]) (by rw [card_fibre H hreg]; exact hd) r t hrt
  exact ⟨q.map (fibreHom H v),
    (Walk.isPath_map_iff_of_injective Subtype.val_injective).mpr hq.isPath,
    fibre_map_support H q hq⟩

private theorem free_fibre_path (v : V) (r : Fibre H v) :
    ∃ t : Fibre H v, ∃ q : (cliqueTruncation H).Walk r.val t.val,
      q.IsPath ∧ ∀ x : H.Dart, x ∈ q.support ↔ x.fst = v := by
  obtain ⟨t,q,hq,_⟩ := extend_heavy_seed (⊥ : SimpleGraph (Fibre H v))
    (Walk.nil : (⊤ : SimpleGraph (Fibre H v)).Walk r r) (by simp) (m := 0) (Nat.zero_le _)
  exact ⟨t,q.map (fibreHom H v),
    (Walk.isPath_map_iff_of_injective Subtype.val_injective).mpr hq.isPath,
    fibre_map_support H q hq⟩

theorem base_hamiltonian_lifts_to_cliqueTruncation
    {d : ℕ} (hreg : ∀ v, H.degree v = d) (hd : 3 ≤ d)
    {a b : V} (p : H.Walk a b) (hp : p.IsHamiltonian) :
    ∃ c e : H.Dart, ∃ P : (cliqueTruncation H).Walk c e, P.IsHamiltonian := by
  classical
  have hplen : 0 < p.length := hamiltonian_length_pos_of_degree H p hp (by rw [hreg]; omega)
  let vertices : Fin (p.length+1) ≃ V :=
    (finCongr p.length_support.symm).trans hp.getVertEquiv
  have hchoose : ∀ i : Fin (p.length+1),
      ∃ B : FullFibreBlock H (vertices i),
        (∀ hi : 0 < i.val, B.first = incoming H p i hi) ∧
        (∀ hi : i.val < p.length, B.last = outgoing H p ⟨i.val,hi⟩) := by
    intro i
    by_cases hi₀ : i.val = 0
    · have hiout : i.val < p.length := by omega
      let r := outgoingPort H p i hiout
      obtain ⟨t,q,hq,hs⟩ := free_fibre_path H (vertices i) r
      let B : FullFibreBlock H (vertices i) := {
        first := t.val
        last := r.val
        walk := q.reverse
        isPath := (Walk.isPath_reverse_iff q).mpr hq
        support := fun x => by simpa only [Walk.support_reverse,List.mem_reverse] using hs x }
      refine ⟨B,?_,?_⟩
      · intro hi
        omega
      · intro _
        rfl
    · have hipos : 0 < i.val := by omega
      by_cases hilast : i.val = p.length
      · let r := incomingPort H p i hipos
        obtain ⟨t,q,hq,hs⟩ := free_fibre_path H (vertices i) r
        let B : FullFibreBlock H (vertices i) := {
          first := r.val
          last := t.val
          walk := q
          isPath := hq
          support := hs }
        refine ⟨B,?_,?_⟩
        · intro _
          rfl
        · intro hi
          omega
      · have hiout : i.val < p.length := by omega
        let r := incomingPort H p i hipos
        let t := outgoingPort H p i hiout
        obtain ⟨q,hq,hs⟩ := fixed_fibre_path H hreg hd (vertices i) r t
          (interior_fibre_ports_ne H p hp i hipos hiout)
        let B : FullFibreBlock H (vertices i) := {
          first := r.val
          last := t.val
          walk := q
          isPath := hq
          support := hs }
        exact ⟨B,fun _ => rfl,fun _ => rfl⟩
  let B := fun i => Classical.choose (hchoose i)
  have hB := fun i => Classical.choose_spec (hchoose i)
  have hlinks : ∀ i : Fin ((p.length+1)-1),
      (B ⟨i.val,by omega⟩).last.symm = (B ⟨i.val+1,by omega⟩).first := by
    intro i
    rw [(hB ⟨i.val,by omega⟩).2 (by change i.val < p.length; have := i.isLt; omega),
      (hB ⟨i.val+1,by omega⟩).1 (by change 0 < i.val+1; omega)]
    exact outgoing_symm_eq_incoming H p ⟨i.val,by omega⟩
  obtain ⟨c,e,P,hP,_,_⟩ := exists_low_of_full_blocks H (by omega) vertices B hlinks
    (fun _ => (0 : ℝ)) 0 0 0 (fun _ => rfl)
    (by intro i; simp [graphWalkWeight])
    (by simp [graphWalkWeight]) (by simp [graphWalkWeight])
  exact ⟨c,e,P,hP⟩

end GillibertFairTraversal.TruncationTraceabilityLift

#print axioms GillibertFairTraversal.TruncationTraceabilityLift.base_hamiltonian_lifts_to_cliqueTruncation
