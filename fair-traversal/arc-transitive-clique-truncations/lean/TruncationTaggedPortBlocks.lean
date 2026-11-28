import TruncationHighVisitOrder
import CliqueTruncationWeightedPorts

/-!
Verified: choose actual tagged HIGH blocks using certified local
weighted path theorems. Exact support, not degree counting, identifies
the singleton, full fibres, and the deleted-port residual.
-/

namespace GillibertFairTraversal.TruncationTaggedPorts

open SimpleGraph WeightedTruncationPorts TruncationHighVisitOrder
open InvariantThresholds IntrinsicTwoValueGain

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj]

omit [Fintype V] [DecidableRel H.Adj] in
theorem dartTag_eq_some_iff (s x : H.Dart) (v : V) :
    dartTag H s x = some v ↔ x.fst = v ∧ x ≠ s := by
  by_cases hx : x = s
  · simp [dartTag,hx]
  · simp [dartTag,hx]

theorem exists_full_tagged_block
    {d : ℕ} (hreg : ∀ v, H.degree v = d) (hd : 4 ≤ d)
    (s : H.Dart) (w : Sym2 H.Dart → ℝ) (D : ℝ)
    (v : V) (hvs : v ≠ s.fst)
    (hrows : ∀ x : Fibre H v, rowWeight (fibreWeight H w v) x = D)
    (r t : Fibre H v) (hrt : r ≠ t) :
    ∃ B : TaggedBlock H s (some v), B.first = r.val ∧ B.last = t.val ∧
      D ≤ graphWalkWeight w B.walk := by
  obtain ⟨q,hq,hs,hw⟩ := exists_full_block H hreg hd w D v hrows r t hrt
  let B : TaggedBlock H s (some v) := {
    first := r.val
    last := t.val
    walk := q
    isPath := hq
    support := fun x => by
      rw [hs x,dartTag_eq_some_iff H s x v]
      constructor
      · intro hx
        refine ⟨hx,?_⟩
        intro he
        exact hvs (hx.symm.trans (congrArg (fun a : H.Dart => a.fst) he))
      · exact And.left }
  exact ⟨B,rfl,rfl,hw⟩

theorem exists_residual_tagged_block
    {d : ℕ} (hreg : ∀ v, H.degree v = d) (hd : 4 ≤ d)
    (s : H.Dart) (w : Sym2 H.Dart → ℝ) (D : ℝ)
    (hrows : ∀ x : Fibre H s.fst, rowWeight (fibreWeight H w s.fst) x = D)
    (r t : Fibre H s.fst)
    (hsr : (⟨s,rfl⟩ : Fibre H s.fst) ≠ r)
    (hst : (⟨s,rfl⟩ : Fibre H s.fst) ≠ t) (hrt : r ≠ t) :
    ∃ B : TaggedBlock H s (some s.fst), B.first = r.val ∧ B.last = t.val ∧
      D + (w s(s,r.val)+w s(s,t.val)-D)/(d-3 : ℕ) ≤ graphWalkWeight w B.walk := by
  obtain ⟨q,hq,hs,hw⟩ := exists_residual_block H hreg hd w D s.fst hrows
    ⟨s,rfl⟩ r t hsr.symm hst.symm hrt
  let B : TaggedBlock H s (some s.fst) := {
    first := r.val
    last := t.val
    walk := q
    isPath := hq
    support := fun x => by rw [hs x,dartTag_eq_some_iff H s x s.fst] }
  exact ⟨B,rfl,rfl,hw⟩

theorem exists_terminal_tagged_block
    {d : ℕ} (hreg : ∀ v, H.degree v = d) (hd : 4 ≤ d)
    (s : H.Dart) (w : Sym2 H.Dart → ℝ) (D R : ℝ) (hR : 0 ≤ R)
    (v : V) (hvs : v ≠ s.fst)
    (hrows : ∀ x : Fibre H v, rowWeight (fibreWeight H w v) x = D)
    (htrans : WeightTransitive (fibreWeight H w v))
    (hexhi : ∃ x y : Fibre H v, x ≠ y ∧ fibreWeight H w v s(x,y) = R)
    (hexlo : ∃ x y : Fibre H v, x ≠ y ∧ fibreWeight H w v s(x,y) = 0)
    (r : Fibre H v) :
    ∃ B : TaggedBlock H s (some v), B.first = r.val ∧
      D ≤ graphWalkWeight w B.walk := by
  obtain ⟨t,q,hq,hs,hw⟩ := exists_free_block H hreg hd w D R v
    hrows htrans hexhi hexlo r
  let B : TaggedBlock H s (some v) := {
    first := r.val
    last := t.val
    walk := q
    isPath := hq
    support := fun x => by
      rw [hs x,dartTag_eq_some_iff H s x v]
      constructor
      · intro hx
        refine ⟨hx,?_⟩
        intro he
        exact hvs (hx.symm.trans (congrArg (fun a : H.Dart => a.fst) he))
      · exact And.left }
  refine ⟨B,rfl,?_⟩
  exact (le_add_of_nonneg_right hR).trans hw

end GillibertFairTraversal.TruncationTaggedPorts

#print axioms GillibertFairTraversal.TruncationTaggedPorts.exists_full_tagged_block
#print axioms GillibertFairTraversal.TruncationTaggedPorts.exists_residual_tagged_block
#print axioms GillibertFairTraversal.TruncationTaggedPorts.exists_terminal_tagged_block
