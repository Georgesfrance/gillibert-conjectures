import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic

namespace GillibertFairTraversal.StrongSnake
open Finset SimpleGraph

private theorem neighbor_selector {V : Type} [Fintype V] [DecidableEq V]
    (F : V → Finset V) (d : ℕ) (hd : 0 < d)
    (row : ∀ x,(F x).card=d)
    (col : ∀ y,(univ.filter fun x => y ∈ F x).card=d) :
    ∃ σ : Equiv.Perm V, ∀ x,σ x ∈ F x := by
  classical
  have hall (A : Finset V) : A.card ≤ (A.biUnion F).card := by
    let U := A.biUnion F
    have hrow (x) (hx : x ∈ A) : (∑ y ∈ U, if y ∈ F x then 1 else 0 : ℕ)=d := by
      rw [← Finset.sum_filter]
      have heq : U.filter (fun y => y ∈ F x) = F x :=
        by
          ext y
          exact ⟨fun h => (mem_filter.mp h).2,fun h =>
            mem_filter.mpr ⟨mem_biUnion.mpr ⟨x,hx,h⟩,h⟩⟩
      simp [heq,row]
    have hcol (y) : (∑ x ∈ A, if y ∈ F x then 1 else 0 : ℕ) ≤ d := by
      rw [←col y, ← Finset.sum_filter]
      simpa using card_le_card (filter_subset_filter _ (subset_univ A) :
        (A.filter fun x => y ∈ F x) ⊆ univ.filter fun x => y ∈ F x)
    have bound : A.card*d ≤ U.card*d := calc
      _ = ∑ x ∈ A,∑ y ∈ U, if y ∈ F x then 1 else 0 := by
        rw [Finset.sum_congr rfl hrow]; simp
      _ = ∑ y ∈ U,∑ x ∈ A, if y ∈ F x then 1 else 0 := sum_comm
      _ ≤ ∑ _y ∈ U,d := sum_le_sum fun y _ => hcol y
      _ = _ := by simp
    exact Nat.le_of_mul_le_mul_right bound hd
  obtain ⟨g,inj,hg⟩ := (all_card_le_biUnion_card_iff_exists_injective F).mp hall
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj),hg⟩

/-- Decompose a finite regular directed relation of degree d into d permutations,
each ordered pair of the relation appearing in precisely one permutation. -/
theorem regular_neighbor_permutations {V : Type} [Fintype V] [DecidableEq V] (d : ℕ)
    (F : V → Finset V) (row : ∀ x,(F x).card=d)
    (col : ∀ y,(univ.filter fun x => y ∈ F x).card=d) :
    ∃ S : List (Equiv.Perm V), S.length=d ∧
      (∀ σ ∈ S,∀ x,σ x ∈ F x) ∧
      ∀ x y,S.countP (fun σ => decide (σ x=y)) = if y ∈ F x then 1 else 0 := by
  classical
  induction d generalizing F with
  | zero =>
    refine ⟨[],rfl,by simp,?_⟩
    intro x y
    simp [Finset.card_eq_zero.mp (row x)]
  | succ d ih =>
    obtain ⟨σ,hσ⟩ := neighbor_selector F (d+1) (by omega) row col
    let U (x : V) := (F x).erase (σ x)
    have hr (x) : (U x).card=d := by simp [U,card_erase_of_mem (hσ x),row]
    have hc (y) : (univ.filter fun x => y ∈ U x).card=d := by
      have eq : (univ.filter fun x => y ∈ U x) =
          (univ.filter fun x => y ∈ F x).erase (σ.symm y) := by
        ext x
        simp only [U,mem_filter,mem_univ,true_and,mem_erase]
        exact and_congr_left' ((not_congr (eq_comm.trans σ.eq_symm_apply.symm)))
      have mem : σ.symm y ∈ univ.filter (fun x => y ∈ F x) := by
        simpa using hσ (σ.symm y)
      rw [eq,card_erase_of_mem mem,col]
      omega
    obtain ⟨S,len,hs,counts⟩ := ih U hr hc
    refine ⟨σ::S,by simp [len],?_,?_⟩
    · intro π h x
      rcases List.mem_cons.mp h with rfl|h
      · exact hσ x
      · exact mem_of_mem_erase (hs _ h x)
    · intro x y
      by_cases h : σ x=y
      · subst y
        simp [counts,U,hσ]
      · simp [h,counts,U,Ne.symm h]

/-- In a finite regular undirected graph the permutations send each vertex
to its neighbors, with each ordered edge hit exactly once. -/
theorem regular_graph_neighbor_permutations {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (reg : ∀ x,G.degree x=d) :
    ∃ S : List (Equiv.Perm V), S.length=d ∧ (∀ σ ∈ S,∀ x,G.Adj x (σ x)) ∧
      ∀ x y,S.countP (fun σ => decide (σ x=y)) = if G.Adj x y then 1 else 0 := by
  have col (y : V) : (univ.filter fun x => y ∈ G.neighborFinset x).card=d := by
    have eq : (univ.filter fun x => y ∈ G.neighborFinset x) = G.neighborFinset y := by
      ext x
      simp only [mem_filter,mem_univ,true_and,mem_neighborFinset]
      exact G.adj_comm x y
    rw [eq,card_neighborFinset_eq_degree,reg]
  obtain ⟨S,len,supp,counts⟩ := regular_neighbor_permutations d (fun x : V => G.neighborFinset x)
    (fun x => (G.card_neighborFinset_eq_degree x).trans (reg x)) col
  refine ⟨S,len,fun σ h x => (G.mem_neighborFinset _ _).mp (supp σ h x),?_⟩
  intro x y
  simpa only [mem_neighborFinset] using counts x y

#print axioms regular_graph_neighbor_permutations
end GillibertFairTraversal.StrongSnake