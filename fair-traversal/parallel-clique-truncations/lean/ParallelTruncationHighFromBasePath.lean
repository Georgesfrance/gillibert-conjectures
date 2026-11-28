import ParallelTruncationHighChoice

/-! SOURCE ONLY. Actual HIGH HP through two parallel copies of the first
base edge. All block paths and all links are derived, not supplied. -/

namespace GillibertFairTraversal.ParallelTruncationHighFromBase
open SimpleGraph ParallelWeightedPorts ParallelTruncationHighChoice
open ParallelTruncationHighLabelAssembly InvariantThresholds IntrinsicTwoValueGain

variable {V : Type} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj] (m : ℕ)

theorem exists_parallel_high_from_base_hamiltonian
    {r : ℕ} (hreg : ∀ v, H.degree v = r) (hr : 2 ≤ r) (hm : 2 ≤ m)
    {a b : V} (p : H.Walk a b) (hp : p.IsHamiltonian)
    (w : Sym2 (ParallelPort H m) → ℝ) (D R beta : ℝ) (hR : 0 ≤ R)
    (hbeta : ∀ a : ParallelPort H m, w s(a,parallelMate H m a) = beta)
    (hrows : ∀ v, ∀ x : Fibre H m v, rowWeight (fibreWeight H m w v) x = D)
    (htrans : ∀ v, WeightTransitive (fibreWeight H m w v))
    (hexhi : ∀ v, ∃ x y : Fibre H m v, x ≠ y ∧ fibreWeight H m w v s(x,y) = R)
    (hexlo : ∀ v, ∃ x y : Fibre H m v, x ≠ y ∧ fibreWeight H m w v s(x,y) = 0) :
    ∃ hlen : 2 ≤ p.length, ∃ c0 c1 : Fin m, ∃ _hc : c0 ≠ c1,
      let i1 : Fin (p.length+1) := ⟨1,by omega⟩
      let s := (ParallelPathPorts.incomingPort H m p i1 (by change (0 : ℕ) < 1; omega) c0).val
      let residual := D + (w s(s,(entryPort H m p (by omega) c0 c1 i1).val) +
        w s(s,(exitPort H m p c0 c1 i1 (by change 1 < p.length; omega)).val) - D)/((r*m-3 : ℕ) : ℝ)
      ∃ c e : ParallelPort H m, ∃ P : (parallelCliqueTruncation H m).Walk c e,
        P.IsHamiltonian ∧ (Fintype.card V : ℝ)*beta +
          ((Fintype.card V-1 : ℕ) : ℝ)*D + residual ≤ graphWalkWeight w P := by
  classical
  have hcard : r < Fintype.card V := by rw [← hreg a]; exact H.degree_lt_card_verts a
  have hlen : 2 ≤ p.length := by rw [hp.length_eq]; omega
  have hd : 4 ≤ r*m := by nlinarith
  let c0 : Fin m := ⟨0,by omega⟩
  let c1 : Fin m := ⟨1,by omega⟩
  have hc : c0 ≠ c1 := by intro he; have := congrArg Fin.val he; dsimp [c0,c1] at this; omega
  refine ⟨hlen,c0,c1,hc,?_⟩
  dsimp only
  let i1 : Fin (p.length+1) := ⟨1,by omega⟩
  let s := (ParallelPathPorts.incomingPort H m p i1 (by change (0 : ℕ) < 1; omega) c0).val
  let residual := D + (w s(s,(entryPort H m p (by omega) c0 c1 i1).val) +
    w s(s,(exitPort H m p c0 c1 i1 (by change 1 < p.length; omega)).val) - D)/((r*m-3 : ℕ) : ℝ)
  obtain ⟨C,hCfirst,hClast,hCcost⟩ := exists_chosen_parallel_high_blocks H m hreg hd
    p hp hlen c0 c1 hc w D R hR hrows htrans hexhi hexlo
  let vertices : Fin (p.length+1) ≃ V := (finCongr p.length_support.symm).trans hp.getVertEquiv
  let B : ∀ tag, TaggedBlock H m s tag := fun tag => match tag with
    | none => singletonBlock H m s
    | some v => {
      first := (C (vertices.symm v)).first
      last := (C (vertices.symm v)).last
      walk := (C (vertices.symm v)).walk
      isPath := (C (vertices.symm v)).isPath
      support := fun x => by
        have hv : p.getVert (vertices.symm v).val = v := vertices.apply_symm_apply v
        rw [(C (vertices.symm v)).support x,hv] }
  have hBfirst (i : Fin (p.length+1)) :
      (B (some (vertices i))).first = (entryPort H m p (by omega) c0 c1 i).val := by
    change (C (vertices.symm (vertices i))).first = _
    rw [vertices.symm_apply_apply]
    exact hCfirst i
  have hBlast (i : Fin (p.length+1)) (hi : i.val < p.length) :
      (B (some (vertices i))).last = (exitPort H m p c0 c1 i hi).val := by
    change (C (vertices.symm (vertices i))).last = _
    rw [vertices.symm_apply_apply]
    exact hClast i hi
  have hBcost (i : Fin (p.length+1)) :
      (if i = i1 then residual else D) ≤ graphWalkWeight w (B (some (vertices i))).walk := by
    change (if i = i1 then residual else D) ≤ graphWalkWeight w (C (vertices.symm (vertices i))).walk
    rw [vertices.symm_apply_apply]
    exact hCcost i
  let L := List.ofFn (fun i : Fin (p.length+1) => some (vertices i))
  let labels := none :: L
  have hn : labels.Nodup := by
    apply List.nodup_cons.mpr
    exact ⟨by simp [L],List.nodup_ofFn.mpr ((Option.some_injective V).comp vertices.injective)⟩
  have hcovers : ∀ tag, tag ∈ labels := by
    intro tag
    cases tag with
    | none => exact List.mem_cons_self
    | some v =>
        exact List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨vertices.symm v,by rw [vertices.apply_symm_apply]⟩)
  have hbase : L.IsChain (fun x y => parallelMate H m (B x).last = (B y).first) := by
    apply List.isChain_ofFn.mpr
    intro k hk
    let i : Fin p.length := ⟨k,by omega⟩
    change parallelMate H m (B (some (vertices i.castSucc))).last = (B (some (vertices i.succ))).first
    calc
      _ = parallelMate H m (exitPort H m p c0 c1 i.castSucc i.isLt).val :=
        congrArg (parallelMate H m) (hBlast i.castSucc i.isLt)
      _ = (entryPort H m p (by omega) c0 c1 i.succ).val := chosen_ports_join H m p (by omega) c0 c1 i
      _ = _ := (hBfirst i.succ).symm
  have hlinks : labels.IsChain (fun x y => parallelMate H m (B x).last = (B y).first) := by
    change (none :: List.ofFn (fun i : Fin (p.length+1) => some (vertices i))).IsChain _
    rw [List.ofFn_succ]
    apply List.isChain_cons_cons.mpr
    constructor
    · have hh := hBfirst (0 : Fin (p.length+1))
      rw [hh]
      change parallelMate H m (parallelMate H m (ParallelPathPorts.outgoing H m p ⟨0,by omega⟩ c0)) = _
      rw [parallelMate_mate]
      rfl
    · simpa only [L, List.ofFn_succ] using hbase
  have hsingle : graphWalkWeight w (B none).walk = 0 := rfl
  have hpivot : residual ≤ graphWalkWeight w (B (some s.1.fst)).walk := by
    change residual ≤ graphWalkWeight w (B (some (vertices i1))).walk
    have hh := hBcost i1
    rw [if_pos rfl] at hh
    exact hh
  have hfull : ∀ v, v ≠ s.1.fst → D ≤ graphWalkWeight w (B (some v)).walk := by
    intro v hv
    let i := vertices.symm v
    have hi : i ≠ i1 := by
      intro he
      have hh : v = vertices i1 := by simpa only [i,Equiv.apply_symm_apply] using congrArg vertices he
      exact hv hh
    have hb := hBcost i
    rw [if_neg hi] at hb
    change D ≤ graphWalkWeight w (B (some (vertices (vertices.symm v)))).walk at hb
    rw [vertices.apply_symm_apply] at hb
    exact hb
  exact exists_high_of_labelled_blocks H m s labels hn hcovers B hlinks w D beta residual
    hbeta hsingle hpivot hfull

end GillibertFairTraversal.ParallelTruncationHighFromBase

#print axioms GillibertFairTraversal.ParallelTruncationHighFromBase.exists_parallel_high_from_base_hamiltonian
