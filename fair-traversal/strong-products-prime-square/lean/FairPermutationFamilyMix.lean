import FairCartesianCoverageBridge
import FairCartesianMixWeights
import FairHamiltonianEndpointCounts

namespace GillibertFairTraversal.PermutationBundle
open SimpleGraph

/-- Path and incidence data obtained from a regular fair graph. -/
structure Family {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ) where
  r : ℕ
  k : ℕ
  t : ℕ
  positive : 0 < r
  covered : 0 < k
  a : Fin r → V
  b : Fin r → V
  path : ∀ i,G.Walk (a i) (b i)
  ham : ∀ i,(path i).IsHamiltonian
  edges : ∀ e ∈ G.edgeSet, (∑ i,(path i).edges.count e) = k
  ends : ∀ x, (∑ i, ((if x=a i then 1 else 0)+(if x=b i then 1 else 0))) = t
  balance : 2*r=d*k+t
  incidence : t*(Fintype.card V-1)=d*k
  degree_pos : 0<d
  degree_bound : d≤Fintype.card V-1

theorem family_exists {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (reg : ∀ x,G.degree x=d) (hn : 2≤Fintype.card V)
    (fg : Fair G) : Nonempty (Family G d) := by
  obtain ⟨r,k,hr,hk,a,b,P,hP,cov⟩ := fg
  obtain ⟨t,_,hN,hR,ht,ends⟩ := exists_uniform_endpoint_count_of_fair_regular_family
    G d r k hn reg a b P hP cov
  have bound := G.degree_lt_card_verts (a ⟨0,hr⟩)
  rw [reg] at bound
  refine ⟨⟨r,k,t,hr,hk,a,b,P,hP,?_,ends,hR.symm,ht,?_,by omega⟩⟩
  · intro e he
    rw [←cov e he,Finset.card_eq_sum_ones,Finset.sum_filter]
    simp_rw [CartesianCoverage.hamiltonian_edge_count _ (hP _) _]
  · by_contra! hz
    have hp := Nat.mul_pos (Nat.mul_pos (by decide : 0<2) hr) (show 0<Fintype.card V-1 by omega)
    simp_all

theorem fair_of_two_weighted_counts {V I J : Type} [Fintype V] [DecidableEq V]
    [Fintype I] [Fintype J] [Nonempty I] (G : SimpleGraph V)
    (S : I → Σ a,Σ b,G.Walk a b) (T : J → Σ a,Σ b,G.Walk a b)
    (hs : ∀ i,(S i).2.2.IsHamiltonian) (ht : ∀ j,(T j).2.2.IsHamiltonian)
    (A B k : ℕ) (hA : 0<A) (hk : 0<k)
    (cov : ∀ e ∈ G.edgeSet,
      A*(∑ i,(S i).2.2.edges.count e)+B*(∑ j,(T j).2.2.edges.count e)=k) : Fair G := by
  classical
  let U : I ⊕ J → Σ a,Σ b,G.Walk a b := Sum.elim S T
  let w : I ⊕ J → ℕ := Sum.elim (fun _ => A) (fun _ => B)
  apply fair_of_natural_weighted_hamiltonian_family G (fun z => (U z).1) (fun z => (U z).2.1)
    (fun z => (U z).2.2) (fun z => by cases z with
      | inl i => exact hs i
      | inr j => exact ht j)
    w ⟨.inl (Classical.choice ‹Nonempty I›),hA⟩ k hk
  intro e he
  rw [Fintype.sum_sum_type]
  change (∑ i,if e ∈ (S i).2.2.edges then A else 0)+(∑ j,if e ∈ (T j).2.2.edges then B else 0)=k
  simp_rw [CartesianCoverage.weighted_mem_eq_mul_count _ (hs _) e A,
    CartesianCoverage.weighted_mem_eq_mul_count _ (ht _) e B]
  simpa only [←Finset.mul_sum] using cov e he

#print axioms family_exists
#print axioms fair_of_two_weighted_counts
end GillibertFairTraversal.PermutationBundle