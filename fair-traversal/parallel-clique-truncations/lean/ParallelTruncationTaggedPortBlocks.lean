import ParallelTruncationHighLabelAssembly
import ParallelCliqueTruncationWeightedPorts

/-!
Verified: choose actual tagged HIGH blocks using certified local
weighted path theorems. Exact support, not degree counting, identifies
the singleton, full fibres, and the deleted-port residual.
-/

namespace GillibertFairTraversal.ParallelTruncationTaggedPorts

open SimpleGraph ParallelWeightedPorts ParallelTruncationHighLabelAssembly
open InvariantThresholds IntrinsicTwoValueGain

variable {V : Type} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj] (m : ℕ)

omit [Fintype V] [DecidableRel H.Adj] in
theorem dartTag_eq_some_iff (s x : (ParallelPort H m)) (v : V) :
    dartTag H m s x = some v ↔ x.1.fst = v ∧ x ≠ s := by
  by_cases hx : x = s
  · simp [dartTag,hx]
  · simp [dartTag,hx]

theorem exists_full_tagged_block
    {d : ℕ} (hreg : ∀ v, H.degree v = d) (hd : 4 ≤ d*m)
    (s : (ParallelPort H m)) (w : Sym2 (ParallelPort H m) → ℝ) (D : ℝ)
    (v : V) (hvs : v ≠ s.1.fst)
    (hrows : ∀ x : Fibre H m v, rowWeight (fibreWeight H m w v) x = D)
    (r t : Fibre H m v) (hrt : r ≠ t) :
    ∃ B : TaggedBlock H m s (some v), B.first = r.val ∧ B.last = t.val ∧
      D ≤ graphWalkWeight w B.walk := by
  obtain ⟨q,hq,hs,hw⟩ := exists_full_block H m hreg hd w D v hrows r t hrt
  let B : TaggedBlock H m s (some v) := {
    first := r.val
    last := t.val
    walk := q
    isPath := hq
    support := fun x => by
      rw [hs x,dartTag_eq_some_iff H m s x v]
      constructor
      · intro hx
        refine ⟨hx,?_⟩
        intro he
        exact hvs (hx.symm.trans (congrArg (fun a : (ParallelPort H m) => a.1.fst) he))
      · exact And.left }
  exact ⟨B,rfl,rfl,hw⟩

theorem exists_residual_tagged_block
    {d : ℕ} (hreg : ∀ v, H.degree v = d) (hd : 4 ≤ d*m)
    (s : (ParallelPort H m)) (w : Sym2 (ParallelPort H m) → ℝ) (D : ℝ)
    (hrows : ∀ x : Fibre H m s.1.fst, rowWeight (fibreWeight H m w s.1.fst) x = D)
    (r t : Fibre H m s.1.fst)
    (hsr : (⟨s,rfl⟩ : Fibre H m s.1.fst) ≠ r)
    (hst : (⟨s,rfl⟩ : Fibre H m s.1.fst) ≠ t) (hrt : r ≠ t) :
    ∃ B : TaggedBlock H m s (some s.1.fst), B.first = r.val ∧ B.last = t.val ∧
      D + (w s(s,r.val)+w s(s,t.val)-D)/(d*m-3 : ℕ) ≤ graphWalkWeight w B.walk := by
  obtain ⟨q,hq,hs,hw⟩ := exists_residual_block H m hreg hd w D s.1.fst hrows
    ⟨s,rfl⟩ r t hsr.symm hst.symm hrt
  let B : TaggedBlock H m s (some s.1.fst) := {
    first := r.val
    last := t.val
    walk := q
    isPath := hq
    support := fun x => by rw [hs x,dartTag_eq_some_iff H m s x s.1.fst] }
  exact ⟨B,rfl,rfl,hw⟩

theorem exists_terminal_tagged_block
    {d : ℕ} (hreg : ∀ v, H.degree v = d) (hd : 4 ≤ d*m)
    (s : (ParallelPort H m)) (w : Sym2 (ParallelPort H m) → ℝ) (D R : ℝ) (hR : 0 ≤ R)
    (v : V) (hvs : v ≠ s.1.fst)
    (hrows : ∀ x : Fibre H m v, rowWeight (fibreWeight H m w v) x = D)
    (htrans : WeightTransitive (fibreWeight H m w v))
    (hexhi : ∃ x y : Fibre H m v, x ≠ y ∧ fibreWeight H m w v s(x,y) = R)
    (hexlo : ∃ x y : Fibre H m v, x ≠ y ∧ fibreWeight H m w v s(x,y) = 0)
    (r : Fibre H m v) :
    ∃ B : TaggedBlock H m s (some v), B.first = r.val ∧
      D ≤ graphWalkWeight w B.walk := by
  obtain ⟨t,q,hq,hs,hw⟩ := exists_free_block H m hreg hd w D R v
    hrows htrans hexhi hexlo r
  let B : TaggedBlock H m s (some v) := {
    first := r.val
    last := t.val
    walk := q
    isPath := hq
    support := fun x => by
      rw [hs x,dartTag_eq_some_iff H m s x v]
      constructor
      · intro hx
        refine ⟨hx,?_⟩
        intro he
        exact hvs (hx.symm.trans (congrArg (fun a : (ParallelPort H m) => a.1.fst) he))
      · exact And.left }
  refine ⟨B,rfl,?_⟩
  exact (le_add_of_nonneg_right hR).trans hw

end GillibertFairTraversal.ParallelTruncationTaggedPorts

#print axioms GillibertFairTraversal.ParallelTruncationTaggedPorts.exists_full_tagged_block
#print axioms GillibertFairTraversal.ParallelTruncationTaggedPorts.exists_residual_tagged_block
#print axioms GillibertFairTraversal.ParallelTruncationTaggedPorts.exists_terminal_tagged_block
