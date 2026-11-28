import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup

/-!
Locally certified. An assembly lemma for the
LOW and HIGH constructions: nonempty disjoint path blocks, genuine
boundary adjacency and full vertex coverage give an actual Hamiltonian
walk. No conclusion is drawn merely from an edge-degree pattern.
-/

namespace GillibertFairTraversal
open SimpleGraph

/-- Assemble specified vertex lists into a genuine spanning simple walk.
The hypotheses are concrete support and adjacency facts, so singleton
blocks and a split clique are allowed without any connectivity shortcut. -/
theorem exists_hamiltonian_with_block_support
    {V : Type*} [Nonempty V] [DecidableEq V] (G : SimpleGraph V) (blocks : List (List V))
    (hnone : [] ∉ blocks)
    (hnodup : ∀ l ∈ blocks, l.Nodup)
    (hdisj : blocks.Pairwise List.Disjoint)
    (hinside : ∀ l ∈ blocks, l.IsChain G.Adj)
    (hboundary : blocks.IsChain (fun l₁ l₂ =>
      ∀ x ∈ l₁.getLast?, ∀ y ∈ l₂.head?, G.Adj x y))
    (hcover : ∀ x : V, ∃ l ∈ blocks, x ∈ l) :
    ∃ a b : V, ∃ p : G.Walk a b,
      p.IsHamiltonian ∧ p.support = blocks.flatten := by
  have hmem (x : V) : x ∈ blocks.flatten := by
    obtain ⟨l,hl,hx⟩ := hcover x
    exact List.mem_flatten.mpr ⟨l,hl,hx⟩
  have hne : blocks.flatten ≠ [] := by
    obtain ⟨x⟩ := ‹Nonempty V›
    intro he
    have hx := hmem x
    rw [he] at hx
    exact List.not_mem_nil hx
  have hc : blocks.flatten.IsChain G.Adj :=
    (List.isChain_flatten hnone).mpr ⟨hinside,hboundary⟩
  have hn : blocks.flatten.Nodup := List.nodup_flatten.mpr ⟨hnodup,hdisj⟩
  let p := Walk.ofSupport blocks.flatten hne hc
  have hs : p.support = blocks.flatten := Walk.support_ofSupport hne hc
  have hp : p.IsPath := by
    apply Walk.IsPath.mk'
    rw [hs]
    exact hn
  refine ⟨_,_,p,?_,hs⟩
  apply hp.isHamiltonian_of_mem
  intro x
  rw [hs]
  exact hmem x

#print axioms exists_hamiltonian_with_block_support
end GillibertFairTraversal
