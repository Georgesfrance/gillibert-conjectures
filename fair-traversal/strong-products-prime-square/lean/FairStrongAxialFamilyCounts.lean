import FairHamiltonianEndpointCounts
import Mathlib

namespace GillibertFairTraversal.StrongSnake
open SimpleGraph Finset

def endpointWeight {V : Type*} [DecidableEq V] (v a b : V) : ℕ :=
  (if v=a then 1 else 0) + (if v=b then 1 else 0)

/-- Aggregate the factor edge and endpoint incidences over all ordered pairs of paths. -/
theorem sum_axial_rows {V W I J T : Type*} [Fintype I] [Fintype J] [Fintype T]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {a b : I → V}
    (P : ∀ i, G.Walk (a i) (b i)) (c d : J → W) (e : Sym2 V) (w : W)
    (k u : ℕ) (cover : (univ.filter fun i => e ∈ (P i).edges).card=k)
    (ends : (∑ j, endpointWeight w (c j) (d j)) = u)
    (count : I → J → T → ℕ)
    (local_count : ∀ i j, (∑ t, count i j t) =
      (if e ∈ (P i).edges then 2 * endpointWeight w (c j) (d j) else 0)) :
    (∑ a : (I × J) × T, count a.1.1 a.1.2 a.2) = 2*u*k := by
  classical
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, local_count]
  simp_rw [Finset.sum_ite_irrel, ← Finset.mul_sum]
  simp [ends,Finset.sum_ite,cover,Nat.mul_comm]

/-- Vertical edges use endpoint incidences of the first path and edge incidences of the second. -/
theorem sum_axial_cols {V W I J T : Type*} [Fintype I] [Fintype J] [Fintype T]
    [DecidableEq V] [DecidableEq W] {H : SimpleGraph W} {c d : J → W}
    (a b : I → V) (Q : ∀ j, H.Walk (c j) (d j)) (x : V) (e : Sym2 W)
    (t l : ℕ) (ends : (∑ i, endpointWeight x (a i) (b i)) = t)
    (cover : (univ.filter fun j => e ∈ (Q j).edges).card=l)
    (count : I → J → T → ℕ)
    (local_count : ∀ i j, (∑ z, count i j z) =
      (if e ∈ (Q j).edges then 2 * endpointWeight x (a i) (b i) else 0)) :
    (∑ a : (I × J) × T, count a.1.1 a.1.2 a.2) = 2*t*l := by
  classical
  simp only [Fintype.sum_prod_type,local_count]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_ite_irrel, ← Finset.mul_sum]
  simp [ends,Finset.sum_ite,cover,Nat.mul_comm]


/-- The two boundary ranks account for the endpoint multiplicity, including singleton paths. -/
theorem endpointWeight_rank {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hp : p.IsHamiltonian) (j : Fin (p.length+1)) :
    endpointWeight (p.getVert j.val) a b =
      (if j.val=0 then 1 else 0)+(if j.val+1=p.length+1 then 1 else 0) := by
  have inj := hp.isPath.getVert_injOn
  have left : p.getVert j.val=a ↔ j.val=0 := by
    constructor
    · intro h
      exact inj (Nat.le_of_lt_succ j.isLt) (Nat.zero_le p.length) (by simpa using h)
    · intro h; rw [h]; simp
  have right : p.getVert j.val=b ↔ j.val+1=p.length+1 := by
    constructor
    · intro h
      have eq := inj (by omega : j.val ≤ p.length) (le_refl p.length)
        (show p.getVert j.val=p.getVert p.length by simpa using h)
      omega
    · intro h
      have eq : j.val=p.length := by omega
      simp [eq]
  simp only [endpointWeight,left,right]

/-- At Hamiltonian ranks, membership in the undirected walk edge list is rank adjacency. -/
theorem factor_edge_at_ranks {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hp : p.IsHamiltonian) (i j : Fin (p.length+1)) :
    s(p.getVert i.val,p.getVert j.val) ∈ p.edges ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [Walk.mk_mem_edges_iff_exists]
  have ij := hp.isPath.getVert_injOn
  constructor
  · rintro ⟨k,hk,he⟩
    rcases Sym2.eq_iff.mp he with ⟨a,b⟩|⟨a,b⟩
    · have hi := ij (Nat.le_of_lt hk) (Nat.le_of_lt_succ i.isLt) a
      have hj := ij hk (Nat.le_of_lt_succ j.isLt) b
      omega
    · have hj := ij (Nat.le_of_lt hk) (Nat.le_of_lt_succ j.isLt) a
      have hi := ij hk (Nat.le_of_lt_succ i.isLt) b
      omega
  · rintro (hi|hj)
    · exact ⟨i.val,by omega,by rw [hi]⟩
    · exact ⟨j.val,by omega,by rw [hj]; exact Sym2.eq_swap⟩

#print axioms endpointWeight_rank
#print axioms factor_edge_at_ranks
#print axioms sum_axial_rows
#print axioms sum_axial_cols
end GillibertFairTraversal.StrongSnake