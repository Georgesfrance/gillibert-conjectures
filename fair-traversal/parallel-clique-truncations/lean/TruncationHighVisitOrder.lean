import TruncationLowBlockAssembly
import WeightedHamiltonianBlockAssembly

/-!
Locally certified HIGH visit labels and their partition of the dart set.
The repeated pivot is split into the first singleton label none and its
later residual label some pivot; every other base vertex has one label.
-/

namespace GillibertFairTraversal.TruncationHighVisitOrder

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj]

/-- A++[pivot]++R is the base Hamiltonian support. Reverse only A. -/
def visitOrder (A : List V) (pivot : V) (R : List V) : List (Option V) :=
  none :: ((A.reverse ++ pivot :: R).map Option.some)

omit [Fintype V] [DecidableEq V] in
theorem reversed_prefix_perm (A : List V) (pivot : V) (R : List V) :
    (A.reverse ++ pivot :: R).Perm (A ++ pivot :: R) :=
  (List.reverse_perm A).append_right (pivot :: R)

omit [Fintype V] [DecidableEq V] in
theorem visitOrder_nodup (A : List V) (pivot : V) (R : List V)
    (hn : (A ++ pivot :: R).Nodup) : (visitOrder A pivot R).Nodup := by
  have hrev : (A.reverse ++ pivot :: R).Nodup :=
    (reversed_prefix_perm A pivot R).nodup_iff.mpr hn
  apply List.nodup_cons.mpr
  constructor
  · simp
  · exact hrev.map (Option.some_injective V)

omit [Fintype V] [DecidableEq V] in
theorem visitOrder_cover (A : List V) (pivot : V) (R : List V)
    (hc : ∀ v, v ∈ A ++ pivot :: R) :
    ∀ tag : Option V, tag ∈ visitOrder A pivot R := by
  intro tag
  cases tag with
  | none => exact List.mem_cons_self
  | some v =>
      have hv := (reversed_prefix_perm A pivot R).mem_iff.mpr (hc v)
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v, hv, rfl⟩)

omit [Fintype V] [DecidableEq V] in
theorem visitOrder_length (A : List V) (pivot : V) (R : List V) :
    (visitOrder A pivot R).length = (A ++ pivot :: R).length + 1 := by
  simp [visitOrder]

/-- The singleton is separated from the residual of its own fibre. -/
def dartTag (s : H.Dart) (x : H.Dart) : Option V :=
  if x = s then none else some x.fst

omit [Fintype V] [DecidableRel H.Adj] in
theorem dartTag_none (s x : H.Dart) : dartTag H s x = none ↔ x = s := by
  by_cases h : x = s <;> simp [dartTag, h]

omit [Fintype V] [DecidableRel H.Adj] in
theorem dartTag_pivot (s x : H.Dart) :
    dartTag H s x = some s.fst ↔ x.fst = s.fst ∧ x ≠ s := by
  by_cases h : x = s <;> simp [dartTag, h]

omit [Fintype V] [DecidableRel H.Adj] in
theorem dartTag_other (s x : H.Dart) (v : V) (hv : v ≠ s.fst) :
    dartTag H s x = some v ↔ x.fst = v := by
  by_cases h : x = s
  · subst x
    simp [dartTag, hv.symm]
  · simp [dartTag, h]

structure TaggedBlock (s : H.Dart) (tag : Option V) where
  first : H.Dart
  last : H.Dart
  walk : (cliqueTruncation H).Walk first last
  isPath : walk.IsPath
  support : ∀ x, x ∈ walk.support ↔ dartTag H s x = tag

def singletonBlock (s : H.Dart) : TaggedBlock H s none where
  first := s
  last := s
  walk := Walk.nil
  isPath := Walk.IsPath.nil
  support x := by simp [dartTag]

omit [Fintype V] [DecidableRel H.Adj] in
theorem taggedBlocks_disjoint (s : H.Dart) (a b : Option V)
    (A : TaggedBlock H s a) (B : TaggedBlock H s b) (hab : a ≠ b) :
    A.walk.support.Disjoint B.walk.support := by
  intro x hx hy
  have hxa := (A.support x).mp hx
  have hyb := (B.support x).mp hy
  exact hab (hxa.symm.trans hyb)

omit [Fintype V] [DecidableRel H.Adj] in
/-- Given concrete joining ports, HIGH's visit order supplies all global
support conditions from actual tagged blocks, not from an edge-degree model. -/
theorem exists_high_support
    (s : H.Dart) (A R : List V)
    (hn : (A ++ s.fst :: R).Nodup) (hc : ∀ v, v ∈ A ++ s.fst :: R)
    (B : ∀ tag, TaggedBlock H s tag)
    (hlinks : (visitOrder A s.fst R).IsChain (fun a b =>
      (B a).last.symm = (B b).first)) :
    ∃ a b : H.Dart, ∃ p : (cliqueTruncation H).Walk a b,
      p.IsHamiltonian ∧ p.support =
        ((visitOrder A s.fst R).map (fun tag => (B tag).walk.support)).flatten := by
  let : Nonempty H.Dart := ⟨s⟩
  let blocks := (visitOrder A s.fst R).map (fun tag => (B tag).walk.support)
  have hnone : [] ∉ blocks := by
    intro he
    obtain ⟨tag, htag, heq⟩ := List.mem_map.mp he
    exact (B tag).walk.support_ne_nil heq
  have hnodup : ∀ l ∈ blocks, l.Nodup := by
    intro l hl
    obtain ⟨tag, htag, rfl⟩ := List.mem_map.mp hl
    exact (B tag).isPath.support_nodup
  have hdisj : blocks.Pairwise List.Disjoint := by
    rw [List.pairwise_map]
    exact (visitOrder_nodup A s.fst R hn).imp
      (fun {a b} hab => taggedBlocks_disjoint H s a b (B a) (B b) hab)
  have hinside : ∀ l ∈ blocks, l.IsChain (cliqueTruncation H).Adj := by
    intro l hl
    obtain ⟨tag, htag, rfl⟩ := List.mem_map.mp hl
    exact (B tag).walk.isChain_adj_support
  have hboundary : blocks.IsChain (fun l r =>
      ∀ x ∈ l.getLast?, ∀ y ∈ r.head?, (cliqueTruncation H).Adj x y) := by
    rw [List.isChain_map]
    apply hlinks.imp
    intro a b hab x hx y hy
    have hx' : (B a).last = x := by
      simpa only [TruncationLowAssembly.walk_last?, Option.mem_some_iff] using hx
    have hy' : (B b).first = y := by
      simpa only [TruncationLowAssembly.walk_head?, Option.mem_some_iff] using hy
    subst x
    subst y
    exact Or.inr hab.symm
  have hcover : ∀ x : H.Dart, ∃ l ∈ blocks, x ∈ l := by
    intro x
    refine ⟨(B (dartTag H s x)).walk.support, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨dartTag H s x, visitOrder_cover A s.fst R hc _, rfl⟩
    · exact ((B (dartTag H s x)).support x).mpr rfl
  exact exists_hamiltonian_with_block_support (cliqueTruncation H) blocks
    hnone hnodup hdisj hinside hboundary hcover

end GillibertFairTraversal.TruncationHighVisitOrder

#print axioms GillibertFairTraversal.TruncationHighVisitOrder.exists_high_support
