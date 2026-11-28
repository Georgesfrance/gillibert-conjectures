import TruncationHighVisitOrder

/-!
Verified exact HIGH cost from real tagged blocks. The block choice
and the links will be derived from the true internal-chord split later;
they are intermediate construction data, not final theorem hypotheses.
-/

namespace GillibertFairTraversal.TruncationHighWeightedAssembly

open SimpleGraph ResidualPermutationWalk BlockListWeight
open TruncationLowAssembly TruncationHighVisitOrder

theorem enumeration_toFinset {T : Type*} [Fintype T] [DecidableEq T]
    (l : List T) (hcover : ∀ x, x ∈ l) : l.toFinset = Finset.univ := by
  ext x
  simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
  exact hcover x

theorem sum_map_enumeration {T : Type*} [Fintype T] [DecidableEq T]
    (l : List T) (hn : l.Nodup) (hcover : ∀ x, x ∈ l) (f : T → ℝ) :
    (l.map f).sum = ∑ x : T, f x := by
  rw [← List.sum_toFinset f hn, enumeration_toFinset l hcover]

theorem enumeration_length {T : Type*} [Fintype T] [DecidableEq T]
    (l : List T) (hn : l.Nodup) (hcover : ∀ x, x ∈ l) :
    l.length = Fintype.card T := by
  have h := List.toFinset_card_of_nodup hn
  rw [enumeration_toFinset l hcover, Finset.card_univ] at h
  exact h.symm

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj]

omit [DecidableRel H.Adj] in
/-- A genuine HIGH Hamiltonian walk with its global weighted lower bound.
The singleton, full fibres, and residual are actual walks in the ambient graph. -/
theorem exists_high_of_tagged_blocks
    (s : H.Dart) (A R : List V)
    (hn : (A ++ s.fst :: R).Nodup) (hc : ∀ v, v ∈ A ++ s.fst :: R)
    (B : ∀ tag, TaggedBlock H s tag)
    (hlinks : (visitOrder A s.fst R).IsChain (fun a b =>
      (B a).last.symm = (B b).first))
    (w : Sym2 H.Dart → ℝ) (D beta residual : ℝ)
    (hbeta : ∀ a : H.Dart, w s(a,a.symm) = beta)
    (hsingle : graphWalkWeight w (B none).walk = 0)
    (hpivot : residual ≤ graphWalkWeight w (B (some s.fst)).walk)
    (hfull : ∀ v, v ≠ s.fst → D ≤ graphWalkWeight w (B (some v)).walk) :
    ∃ a b : H.Dart, ∃ p : (cliqueTruncation H).Walk a b,
      p.IsHamiltonian ∧
        (Fintype.card V : ℝ) * beta + ((Fintype.card V - 1 : ℕ) : ℝ) * D + residual
          ≤ graphWalkWeight w p := by
  classical
  let tags := visitOrder A s.fst R
  let blocks := tags.map (fun tag => (B tag).walk.support)
  let C : Option V → ℝ := fun tag => graphWalkWeight w (B tag).walk
  have htagsN : tags.Nodup := visitOrder_nodup A s.fst R hn
  have htagsC : ∀ tag, tag ∈ tags := visitOrder_cover A s.fst R hc
  have hbaseLength : (A ++ s.fst :: R).length = Fintype.card V :=
    enumeration_length _ hn hc
  have htagsLength : tags.length = Fintype.card V + 1 := by
    rw [visitOrder_length, hbaseLength]
  have hnone : [] ∉ blocks := by
    intro he
    obtain ⟨tag, htag, heq⟩ := List.mem_map.mp he
    exact (B tag).walk.support_ne_nil heq
  have hseams : blocks.IsChain
      (fun l r => seamWeight (fun x y => w s(x,y)) l r = beta) := by
    rw [List.isChain_map]
    apply hlinks.imp
    intro a b hab
    simp only [seamWeight, walk_head?, walk_last?]
    rw [← hab]
    exact hbeta _
  have hboundaryCost : boundaryWeight (fun x y => w s(x,y)) blocks =
      (Fintype.card V : ℝ) * beta := by
    have h := boundaryWeight_const (fun x y => w s(x,y)) beta blocks hseams
    simpa only [blocks, List.length_map, htagsLength, Nat.add_sub_cancel] using h
  have hinternal : (blocks.map (listCost (fun x y => w s(x,y)))).sum =
      ∑ tag : Option V, C tag := by
    have hsum := sum_map_enumeration tags htagsN htagsC C
    simpa only [blocks, List.map_map, C, Function.comp_def, graphWalkWeight_eq_listCost] using hsum
  have hrestCard : Fintype.card {v : V // v ≠ s.fst} = Fintype.card V - 1 := by
    rw [Fintype.card_subtype_compl (fun v : V => v = s.fst), Fintype.card_subtype_eq]
  have hrest : ((Fintype.card V - 1 : ℕ) : ℝ) * D ≤
      ∑ v : {v : V // v ≠ s.fst}, C (some v.1) := by
    calc
      _ = ∑ _v : {v : V // v ≠ s.fst}, D := by simp [hrestCard]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro v hv
        exact hfull v.1 v.2
  have hsumBound : ((Fintype.card V - 1 : ℕ) : ℝ) * D + residual ≤
      ∑ tag : Option V, C tag := by
    rw [Fintype.sum_option,
      Fintype.sum_eq_add_sum_subtype_ne (fun v : V => C (some v)) s.fst]
    change ((Fintype.card V - 1 : ℕ) : ℝ) * D + residual ≤
      C none + (C (some s.fst) + ∑ v : {v : V // v ≠ s.fst}, C (some v.1))
    have hz : C none = 0 := hsingle
    have hp : residual ≤ C (some s.fst) := hpivot
    linarith
  obtain ⟨a, b, p, hp, hs⟩ := exists_high_support H s A R hn hc B hlinks
  have hweight : graphWalkWeight w p =
      (∑ tag : Option V, C tag) + (Fintype.card V : ℝ) * beta := by
    rw [graphWalkWeight_eq_listCost, hs, listCost_flatten _ _ hnone,
      hinternal, hboundaryCost]
  refine ⟨a, b, p, hp, ?_⟩
  rw [hweight]
  linarith

end GillibertFairTraversal.TruncationHighWeightedAssembly

#print axioms GillibertFairTraversal.TruncationHighWeightedAssembly.exists_high_of_tagged_blocks
