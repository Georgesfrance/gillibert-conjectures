import FairStrongOddRectangularAssembly
import FairStrongNeighborPermutations
namespace GillibertFairTraversal.StrongSnake.Rectangular
open SimpleGraph Finset

private theorem count_indexed {A : Type} (S : List A) (p : A → Bool) :
    (∑ i : Fin S.length,if p (S.get i) then 1 else 0 : ℕ)=S.countP p := by
  induction S with
  | nil => simp
  | cons a S ih =>
    change (∑ i : Fin (S.length+1),if p ((a::S).get i) then 1 else 0 : ℕ)=_
    rw [Fin.sum_univ_succ]
    change (if p a then 1 else 0)+(∑ i : Fin S.length, if p (S.get i) then 1 else 0 : ℕ)=_
    rw [ih,List.countP_cons,Nat.add_comm]

theorem indexed_permutations {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (e : ℕ) (reg : ∀ u,H.degree u=e) :
    ∃ σ : Fin e → Equiv.Perm W, (∀ i u,H.Adj u (σ i u)) ∧
    ∀ u v,H.Adj u v → (∑ i, if σ i u=v then 2 else 0 : ℕ)=2 := by
  obtain ⟨S,rfl,moves,hits⟩ := regular_graph_neighbor_permutations H e reg
  refine ⟨S.get, fun i => moves _ (List.get_mem ..),?_⟩
  intro u v adj
  have h := count_indexed S (fun σ => decide (σ u=v))
  simp only [decide_eq_true_eq,hits,adj,ite_true] at h
  have htwo (i : Fin S.length) : (if S.get i u=v then 2 else 0 : ℕ)=
       2*(if S.get i u=v then 1 else 0) := by split <;> simp
  simp_rw [htwo,←Finset.mul_sum,h,Nat.mul_one]

theorem assemble_odd_pair {V W : Type} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {e : ℕ} {a b : V} {c f : W}
    (p : G.Walk a b) (q : H.Walk c f) (σ : Fin e → Equiv.Perm W)
    (each : ∀ u v,H.Adj u v → (∑ i, if σ i u=v then 2 else 0 : ℕ)=2)
    (par : V → Bool)
    (start finish : Fin e → Bool → V×W)
    (w : ∀ i r, (strongProd G H).Walk (start i r) (finish i r))
    (ham : ∀ i r,(w i r).IsHamiltonian)
    (row : ∀ i u x y,G.Adj x y → ∑ r,(w i r).edges.count s((x,u),(y,u))=0)
    (col : ∀ i x u v,H.Adj u v → ∑ r,(w i r).edges.count s((x,u),(x,v))=
      if s(u,v)∈q.edges then endpointWeight x a b else 0)
    (diag : ∀ i x y u v,G.Adj x y → H.Adj u v → ∑ r,(w i r).edges.count s((x,u),(y,v))=
      if s(x,y)∈p.edges then
        (if (if par x then σ i u=v else σ i v=u) then 2 else 0) else 0) :
    Nonempty (OddPair G H e p q) := by
  refine ⟨⟨fun j=> start j.1 j.2,fun j=> finish j.1 j.2,fun j=> w j.1 j.2,fun j => ham j.1 j.2,?_,?_,?_⟩⟩
  · intro u x y h
    rw [Fintype.sum_prod_type]
    simp only [row _ _ _ _ h,Finset.sum_const_zero]
  · intro x u v h
    rw [Fintype.sum_prod_type]
    simp_rw [col _ _ _ _ h]
    split <;> simp_all
  · intro x y u v h h'
    rw [Fintype.sum_prod_type]
    simp_rw [diag _ _ _ _ _ h h']
    by_cases edge : s(x,y)∈p.edges
    · cases par x <;> simp [edge,each u v h',each v u h'.symm]
    · simp [edge]

end GillibertFairTraversal.StrongSnake.Rectangular