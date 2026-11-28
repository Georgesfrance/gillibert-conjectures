import ParallelTruncationLowBlockAssembly
import TruncationHighWeightedAssembly

/-! Locally verified abstract HIGH assembly over an arbitrary
duplicate-free covering list of labels. Actual blocks and joining ports
are intermediate construction data, to be derived from the base path. -/

namespace GillibertFairTraversal.ParallelTruncationHighLabelAssembly
open SimpleGraph ResidualPermutationWalk BlockListWeight
open ParallelTruncationLowAssembly TruncationHighWeightedAssembly

variable {V : Type} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj] (m : ℕ)

def dartTag (s x : ParallelPort H m) : Option V :=
  if x = s then none else some x.1.fst

structure TaggedBlock (s : ParallelPort H m) (tag : Option V) where
  first : ParallelPort H m
  last : ParallelPort H m
  walk : (parallelCliqueTruncation H m).Walk first last
  isPath : walk.IsPath
  support : ∀ x, x ∈ walk.support ↔ dartTag H m s x = tag

def singletonBlock (s : ParallelPort H m) : TaggedBlock H m s none where
  first := s
  last := s
  walk := Walk.nil
  isPath := by simp
  support x := by
    by_cases hx : x = s <;> simp [dartTag,hx]

omit [Fintype V] [DecidableRel H.Adj] in
theorem taggedBlocks_disjoint (s : ParallelPort H m) (a b : Option V)
    (A : TaggedBlock H m s a) (B : TaggedBlock H m s b) (hab : a ≠ b) :
    A.walk.support.Disjoint B.walk.support := by
  intro x hx hy
  exact hab (((A.support x).mp hx).symm.trans ((B.support x).mp hy))

omit [Fintype V] [DecidableRel H.Adj] in
theorem exists_high_support_of_labels
    (s : (ParallelPort H m)) (labels : List (Option V))
    (hn : labels.Nodup) (hc : ∀ tag, tag ∈ labels)
    (B : ∀ tag, TaggedBlock H m s tag)
    (hlinks : labels.IsChain (fun a b => parallelMate H m (B a).last = (B b).first)) :
    ∃ a b : (ParallelPort H m), ∃ p : (parallelCliqueTruncation H m).Walk a b,
      p.IsHamiltonian ∧ p.support = (labels.map (fun tag => (B tag).walk.support)).flatten := by
  let : Nonempty (ParallelPort H m) := ⟨s⟩
  let blocks := labels.map (fun tag => (B tag).walk.support)
  have hnone : [] ∉ blocks := by
    intro he
    obtain ⟨tag,_,heq⟩ := List.mem_map.mp he
    exact (B tag).walk.support_ne_nil heq
  have hnodup : ∀ l ∈ blocks, l.Nodup := by
    intro l hl
    obtain ⟨tag,_,rfl⟩ := List.mem_map.mp hl
    exact (B tag).isPath.support_nodup
  have hdisj : blocks.Pairwise List.Disjoint := by
    rw [List.pairwise_map]
    exact hn.imp (fun {a b} hab => taggedBlocks_disjoint H m s a b (B a) (B b) hab)
  have hinside : ∀ l ∈ blocks, l.IsChain (parallelCliqueTruncation H m).Adj := by
    intro l hl
    obtain ⟨tag,_,rfl⟩ := List.mem_map.mp hl
    exact (B tag).walk.isChain_adj_support
  have hboundary : blocks.IsChain (fun l r =>
      ∀ x ∈ l.getLast?, ∀ y ∈ r.head?, (parallelCliqueTruncation H m).Adj x y) := by
    rw [List.isChain_map]
    apply hlinks.imp
    intro a b hab x hx y hy
    have hx' : (B a).last = x := by
      simpa only [walk_last?,Option.mem_some_iff] using hx
    have hy' : (B b).first = y := by
      simpa only [walk_head?,Option.mem_some_iff] using hy
    subst x
    subst y
    exact Or.inr hab.symm
  have hcover : ∀ x : (ParallelPort H m), ∃ l ∈ blocks, x ∈ l := by
    intro x
    refine ⟨(B (dartTag H m s x)).walk.support,?_,?_⟩
    · exact List.mem_map.mpr ⟨dartTag H m s x,hc _,rfl⟩
    · exact ((B (dartTag H m s x)).support x).mpr rfl
  exact exists_hamiltonian_with_block_support (parallelCliqueTruncation H m) blocks
    hnone hnodup hdisj hinside hboundary hcover

omit [DecidableRel H.Adj] in
theorem exists_high_of_labelled_blocks
    (s : (ParallelPort H m)) (labels : List (Option V))
    (hn : labels.Nodup) (hc : ∀ tag, tag ∈ labels)
    (B : ∀ tag, TaggedBlock H m s tag)
    (hlinks : labels.IsChain (fun a b => parallelMate H m (B a).last = (B b).first))
    (w : Sym2 (ParallelPort H m) → ℝ) (D beta residual : ℝ)
    (hbeta : ∀ a : (ParallelPort H m), w s(a,parallelMate H m a) = beta)
    (hsingle : graphWalkWeight w (B none).walk = 0)
    (hpivot : residual ≤ graphWalkWeight w (B (some s.1.fst)).walk)
    (hfull : ∀ v, v ≠ s.1.fst → D ≤ graphWalkWeight w (B (some v)).walk) :
    ∃ a b : (ParallelPort H m), ∃ p : (parallelCliqueTruncation H m).Walk a b,
      p.IsHamiltonian ∧
        (Fintype.card V : ℝ) * beta + ((Fintype.card V - 1 : ℕ) : ℝ) * D + residual
          ≤ graphWalkWeight w p := by
  classical
  let blocks := labels.map (fun tag => (B tag).walk.support)
  let C : Option V → ℝ := fun tag => graphWalkWeight w (B tag).walk
  have hlabelsLength : labels.length = Fintype.card V + 1 := by
    simpa only [Fintype.card_option] using enumeration_length labels hn hc
  have hnone : [] ∉ blocks := by
    intro he
    obtain ⟨tag,_,heq⟩ := List.mem_map.mp he
    exact (B tag).walk.support_ne_nil heq
  have hseams : blocks.IsChain
      (fun l r => seamWeight (fun x y => w s(x,y)) l r = beta) := by
    rw [List.isChain_map]
    apply hlinks.imp
    intro a b hab
    simp only [seamWeight,walk_head?,walk_last?]
    rw [← hab]
    exact hbeta _
  have hboundaryCost : boundaryWeight (fun x y => w s(x,y)) blocks =
      (Fintype.card V : ℝ) * beta := by
    have h := boundaryWeight_const (fun x y => w s(x,y)) beta blocks hseams
    simpa only [blocks,List.length_map,hlabelsLength,Nat.add_sub_cancel] using h
  have hinternal : (blocks.map (listCost (fun x y => w s(x,y)))).sum =
      ∑ tag : Option V, C tag := by
    have hsum := sum_map_enumeration labels hn hc C
    simpa only [blocks,List.map_map,C,Function.comp_def,graphWalkWeight_eq_listCost] using hsum
  have hrestCard : Fintype.card {v : V // v ≠ s.1.fst} = Fintype.card V - 1 := by
    rw [Fintype.card_subtype_compl (fun v : V => v = s.1.fst),Fintype.card_subtype_eq]
  have hrest : ((Fintype.card V - 1 : ℕ) : ℝ) * D ≤
      ∑ v : {v : V // v ≠ s.1.fst}, C (some v.1) := by
    calc
      _ = ∑ _v : {v : V // v ≠ s.1.fst}, D := by simp [hrestCard]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro v _
        exact hfull v.1 v.2
  have hsumBound : ((Fintype.card V - 1 : ℕ) : ℝ) * D + residual ≤
      ∑ tag : Option V, C tag := by
    rw [Fintype.sum_option,
      Fintype.sum_eq_add_sum_subtype_ne (fun v : V => C (some v)) s.1.fst]
    change ((Fintype.card V - 1 : ℕ) : ℝ) * D + residual ≤
      C none + (C (some s.1.fst) + ∑ v : {v : V // v ≠ s.1.fst}, C (some v.1))
    have hz : C none = 0 := hsingle
    have hp : residual ≤ C (some s.1.fst) := hpivot
    linarith
  obtain ⟨a,b,p,hp,hs⟩ := exists_high_support_of_labels H m s labels hn hc B hlinks
  have hweight : graphWalkWeight w p =
      (∑ tag : Option V, C tag) + (Fintype.card V : ℝ) * beta := by
    rw [graphWalkWeight_eq_listCost,hs,listCost_flatten _ _ hnone,hinternal,hboundaryCost]
  refine ⟨a,b,p,hp,?_⟩
  rw [hweight]
  linarith

end GillibertFairTraversal.ParallelTruncationHighLabelAssembly

#print axioms GillibertFairTraversal.ParallelTruncationHighLabelAssembly.exists_high_support_of_labels
#print axioms GillibertFairTraversal.ParallelTruncationHighLabelAssembly.exists_high_of_labelled_blocks
