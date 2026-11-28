import TruncationHighRouteLinks
import TruncationHighLabelAssembly

/-! Verified construction of HIGH from the actual Hamiltonian base path.
The chord index, all fibre walks, label permutation, and joining ports
are derived. Only intermediate local invariant-weight data are inputs;
they will be derived from the genuine arc action in the final wrapper. -/

namespace GillibertFairTraversal.TruncationHighFromBase

open SimpleGraph WeightedTruncationPorts HamiltonianPathPorts HamiltonianChordIndex
open TruncationHighChosenPorts TruncationHighIndexOrder TruncationHighRouteLinks
open TruncationHighVisitOrder TruncationHighLabelAssembly
open InvariantThresholds IntrinsicTwoValueGain

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj]

theorem exists_high_from_base_hamiltonian
    {d : ℕ} (hreg : ∀ v, H.degree v = d) (hd : 4 ≤ d)
    {a b : V} (p : H.Walk a b) (hp : p.IsHamiltonian)
    (w : Sym2 H.Dart → ℝ) (D R beta : ℝ) (hR : 0 ≤ R)
    (hbeta : ∀ a : H.Dart, w s(a,a.symm) = beta)
    (hrows : ∀ v, ∀ x : Fibre H v, rowWeight (fibreWeight H w v) x = D)
    (htrans : ∀ v, WeightTransitive (fibreWeight H w v))
    (hexhi : ∀ v, ∃ x y : Fibre H v, x ≠ y ∧ fibreWeight H w v s(x,y) = R)
    (hexlo : ∀ v, ∃ x y : Fibre H v, x ≠ y ∧ fibreWeight H w v s(x,y) = 0) :
    ∃ j : Fin (p.length+1), ∃ hj2 : 2 ≤ j.val, ∃ hj : j.val < p.length,
      ∃ hau : H.Adj (p.getVert 0) (p.getVert j.val),
      let s := singletonDart H p j (by omega)
      let residual := D + (w s(s,(chordDart H p j hau).symm) +
        w s(s,outgoing H p ⟨j.val,hj⟩) - D) / ((d-3 : ℕ) : ℝ)
      ∃ c e : H.Dart, ∃ P : (cliqueTruncation H).Walk c e,
        P.IsHamiltonian ∧ (Fintype.card V : ℝ)*beta +
          ((Fintype.card V-1 : ℕ) : ℝ)*D + residual ≤ graphWalkWeight w P := by
  classical
  obtain ⟨j,hj2,hj,hau⟩ := exists_internal_chord_index H p hp (by rw [hreg]; exact hd)
  refine ⟨j,hj2,hj,hau,?_⟩
  dsimp only
  let s := singletonDart H p j (by omega)
  let residual := D + (w s(s,(chordDart H p j hau).symm) +
    w s(s,outgoing H p ⟨j.val,hj⟩) - D) / ((d-3 : ℕ) : ℝ)
  obtain ⟨C,hCfirst,hClast,hCcost⟩ := exists_chosen_high_blocks H hreg hd
    p hp j hj2 hj hau w D R hR hrows htrans hexhi hexlo
  let vertices : Fin (p.length+1) ≃ V :=
    (finCongr p.length_support.symm).trans hp.getVertEquiv
  let B : ∀ tag, TaggedBlock H s tag := fun tag => match tag with
    | none => singletonBlock H s
    | some v => {
        first := (C (vertices.symm v)).first
        last := (C (vertices.symm v)).last
        walk := (C (vertices.symm v)).walk
        isPath := (C (vertices.symm v)).isPath
        support := fun x => by
          have hv : p.getVert (vertices.symm v).val = v := vertices.apply_symm_apply v
          rw [(C (vertices.symm v)).support x,hv] }
  have hBfirst (i : Fin (p.length+1)) :
      (B (some (vertices i))).first = entryDart H p j hj hau i := by
    change (C (vertices.symm (vertices i))).first = _
    rw [vertices.symm_apply_apply]
    exact hCfirst i
  have hBlast (i : Fin (p.length+1)) (hi : i.val < p.length) :
      (B (some (vertices i))).last = exitDart H p j hau i hi := by
    change (C (vertices.symm (vertices i))).last = _
    rw [vertices.symm_apply_apply]
    exact hClast i hi
  have hBcost (i : Fin (p.length+1)) :
      (if i = j then residual else D) ≤ graphWalkWeight w (B (some (vertices i))).walk := by
    change (if i = j then residual else D) ≤ graphWalkWeight w (C (vertices.symm (vertices i))).walk
    rw [vertices.symm_apply_apply]
    exact hCcost i
  let E : Fin (p.length+2) ≃ Option V :=
    (highIndexEquiv j.isLt).trans (Equiv.optionCongr vertices)
  let labels := List.ofFn E
  have hn : labels.Nodup := List.nodup_ofFn.mpr E.injective
  have hc : ∀ tag, tag ∈ labels := by
    intro tag
    exact List.mem_ofFn.mpr ⟨E.symm tag,E.apply_symm_apply tag⟩
  have hfirst (k : Fin (p.length+2)) :
      (B (E k)).first = routeFirst H p j hj2 hj hau k := by
    change (B ((Equiv.optionCongr vertices) (highIndex j.isLt k))).first = _
    unfold routeFirst
    cases he : highIndex j.isLt k with
    | none => rfl
    | some i => exact hBfirst i
  have hlast (k : Fin (p.length+1)) :
      (B (E k.castSucc)).last = routeLast H p j hj2 hj hau k.castSucc := by
    let k' : Fin (p.length+2) := k.castSucc
    change (B ((Equiv.optionCongr vertices) (highIndex j.isLt k'))).last =
      routeLast H p j hj2 hj hau k'
    unfold routeLast
    cases he : highIndex j.isLt k' with
    | none => rfl
    | some i =>
        have hi : i.val < p.length := by
          have hback : highIndexInv j.isLt (some i) = k' := by
            rw [← he]
            exact highIndex_left_inv j.isLt k'
          by_contra hi
          have hiveq : i.val = p.length := by have := i.isLt; omega
          have hnleft : ¬ i.val < j.val := by omega
          have hv := congrArg Fin.val hback
          simp only [highIndexInv,dif_neg hnleft] at hv
          have hk := k.isLt
          change i.val+1 = k.val at hv
          omega
        change (B (some (vertices i))).last = _
        rw [hBlast i hi]
        simp only [dif_pos hi]
  have hlinks : labels.IsChain (fun x y => (B x).last.symm = (B y).first) := by
    apply List.isChain_ofFn.mpr
    intro k hk
    let i : Fin (p.length+1) := ⟨k,by omega⟩
    change (B (E i.castSucc)).last.symm = (B (E i.succ)).first
    calc
      _ = (routeLast H p j hj2 hj hau i.castSucc).symm := congrArg Dart.symm (hlast i)
      _ = routeFirst H p j hj2 hj hau i.succ := route_links H p j hj2 hj hau i
      _ = _ := (hfirst i.succ).symm
  have hsingle : graphWalkWeight w (B none).walk = 0 := rfl
  have hpivot : residual ≤ graphWalkWeight w (B (some s.fst)).walk := by
    change residual ≤ graphWalkWeight w (B (some (vertices j))).walk
    have hh := hBcost j
    rw [if_pos rfl] at hh
    exact hh
  have hfull : ∀ v, v ≠ s.fst → D ≤ graphWalkWeight w (B (some v)).walk := by
    intro v hv
    let i := vertices.symm v
    have hi : i ≠ j := by
      intro he
      have hh : v = vertices j := by simpa only [i,Equiv.apply_symm_apply] using congrArg vertices he
      exact hv hh
    have hb := hBcost i
    rw [if_neg hi] at hb
    change D ≤ graphWalkWeight w (B (some (vertices (vertices.symm v)))).walk at hb
    rw [vertices.apply_symm_apply] at hb
    exact hb
  exact exists_high_of_labelled_blocks H s labels hn hc B hlinks w D beta residual
    hbeta hsingle hpivot hfull

end GillibertFairTraversal.TruncationHighFromBase

#print axioms GillibertFairTraversal.TruncationHighFromBase.exists_high_from_base_hamiltonian
