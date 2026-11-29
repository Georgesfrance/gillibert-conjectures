import FairStrongOddShearEdges
import FairStrongAxialFamilyCounts

namespace GillibertFairTraversal.StrongSnake.OddShear
open SimpleGraph Finset

variable {V W : Type} [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
  {a b : V} {c d : W}

noncomputable def rank (p : G.Walk a b) (hp : p.IsHamiltonian) :
    V ≃ Fin (p.length+1) := (Equiv.ofBijective (pathHom p) (pathHom_bijective p hp)).symm

@[simp] theorem rank_get (p : G.Walk a b) (hp : p.IsHamiltonian) (i : Fin (p.length+1)) :
    rank p hp (p.getVert i.val)=i := (rank p hp).apply_symm_apply i
@[simp] theorem get_rank (p : G.Walk a b) (hp : p.IsHamiltonian) (v : V) :
    p.getVert (rank p hp v).val=v := (rank p hp).symm_apply_apply v

theorem flip_twice {m : ℕ} (r : Bool) (x : Fin m) : flip r (flip r x)=x := by
  cases r <;> simp [flip]

theorem flip_close {m : ℕ} (r : Bool) {x z : Fin m} :
    AdjacentRank (flip r x) (flip r z) ↔ AdjacentRank x z := by
  unfold AdjacentRank; cases r <;> simp [flip,Fin.rev] <;> omega

private theorem flip_parity {k : ℕ} (odd : Odd (k+1)) (r : Bool) (x : Fin (k+1)) :
    (flip r x).val%2=x.val%2 := by
  obtain ⟨l,hl⟩ := odd
  cases r <;> simp [flip,Fin.rev] <;> omega

private theorem row_point {m : ℕ} (σ : Equiv.Perm W) {i j : Fin m} (ij : AdjacentRank i j)
    (u v : W) : (∃ w, rowMap σ i w=u ∧ rowMap σ j w=v) ↔
    (if i.val%2=0 then σ u=v else σ v=u) := by
  unfold AdjacentRank at ij
  by_cases h : i.val%2=0
  · have k : j.val%2≠0 := by omega
    simp [rowMap,h,k]
  · have k : j.val%2=0 := by omega
    simp [rowMap,h,k]

private theorem row_iff (p : G.Walk a b) (hp : p.IsHamiltonian) (odd : Odd (p.length+1))
    (σ : Equiv.Perm W) (r : Bool) (x y : V) (u v : W) :
    rowEdge p σ r s((x,u),(y,v)) ↔
      s(x,y)∈p.edges ∧ (if (rank p hp x).val%2=0 then σ u=v else σ v=u) := by
  let i := rank p hp x
  let j := rank p hp y
  have edge : s(x,y)∈p.edges ↔ AdjacentRank i j := by
    simpa only [i,j,get_rank,AdjacentRank] using factor_edge_at_ranks p hp i j
  have inj (l : Fin (p.length+1)) (z : V) (h : p.getVert (flip r l).val=z) :
      l=flip r (rank p hp z) := by
    have eq := congrArg (rank p hp) h
    rw [rank_get] at eq
    rw [←eq,flip_twice]
  rw [edge]
  constructor
  · rintro ⟨k,l,w,kl,eq⟩
    have ordered : ∃ k l, AdjacentRank k l ∧ point p σ r k w=(x,u) ∧ point p σ r l w=(y,v) := by
      rcases Sym2.eq_iff.mp eq with h|h
      · exact ⟨k,l,kl,h.1.symm,h.2.symm⟩
      · exact ⟨l,k,kl.symm,h.1.symm,h.2.symm⟩
    obtain ⟨k,l,kl,hk,hl⟩ := ordered
    have kx := inj k x (congrArg Prod.fst hk)
    have ly := inj l y (congrArg Prod.fst hl)
    subst k; subst l
    refine ⟨(flip_close r).mp kl,?_⟩
    have pr := (row_point σ kl u v).mp ⟨w,congrArg Prod.snd hk,congrArg Prod.snd hl⟩
    simpa only [flip_parity odd] using pr
  · rintro ⟨ij,pr⟩
    have kl := (flip_close r).mpr ij
    obtain ⟨w,hu,hv⟩ := (row_point σ kl u v).mpr (by simpa only [i,flip_parity odd] using pr)
    refine ⟨flip r i,flip r j,w,kl,Sym2.eq_iff.mpr (.inl ⟨?_,?_⟩)⟩
    · exact Prod.ext (by simp [point,flip_twice,i]) hu.symm
    · exact Prod.ext (by simp [point,flip_twice,j]) hv.symm


private theorem connector_same (p : G.Walk a b) (q : H.Walk c d) (r : Bool)
    {x y : V} {u v : W} (h : connectorEdge p q r s((x,u),(y,v))) : x=y := by
  obtain ⟨i,j,ij,h⟩ := h
  rcases Sym2.eq_iff.mp h with e|e <;>
    exact (congrArg Prod.fst e.1).trans (congrArg Prod.fst e.2).symm

private theorem connector_mem (p : G.Walk a b) (q : H.Walk c d) (r : Bool)
    {x : V} {u v : W} (h : connectorEdge p q r s((x,u),(x,v))) : s(u,v)∈q.edges := by
  obtain ⟨i,j,ij,h⟩ := h
  rw [q.mk_mem_edges_iff_exists]
  refine ⟨i.val,by omega,?_⟩
  rw [ij]
  have e := congrArg (Sym2.map (Prod.snd : V×W → W)) h
  exact e.symm

private theorem connector_at (p : G.Walk a b) (q : H.Walk c d) (hq : q.IsHamiltonian) (r : Bool)
    (x : V) (i j : Fin (q.length+1)) (ij : i.val+1=j.val) :
    connectorEdge p q r s((x,q.getVert i.val),(x,q.getVert j.val)) ↔
      x=p.getVert (flip r (turnCol p.length i)).val := by
  constructor
  · rintro ⟨k,l,kl,eq⟩
    rcases Sym2.eq_iff.mp eq with e|e
    · have ik := congrArg (rank q hq) (congrArg Prod.snd e.1)
      change rank q hq (q.getVert i.val)=rank q hq (q.getVert k.val) at ik
      simp only [rank_get] at ik
      subst k
      exact congrArg Prod.fst e.1
    · have il := congrArg (rank q hq) (congrArg Prod.snd e.1)
      have jk := congrArg (rank q hq) (congrArg Prod.snd e.2)
      change rank q hq (q.getVert i.val)=rank q hq (q.getVert l.val) at il
      change rank q hq (q.getVert j.val)=rank q hq (q.getVert k.val) at jk
      simp only [rank_get] at il jk
      subst l; subst k; omega
  · intro eq
    exact ⟨i,j,ij,by subst x; rfl⟩

theorem connector_count (p : G.Walk a b) (q : H.Walk c d) (hq : q.IsHamiltonian)
    (x : V) (u v : W) :
    (∑ r : Bool, @ite ℕ (connectorEdge p q r s((x,u),(x,v))) (Classical.propDecidable _) 1 0) =
      if s(u,v)∈q.edges then endpointWeight x a b else 0 := by
  classical
  by_cases he : s(u,v)∈q.edges
  · obtain ⟨k,hk,h⟩ := q.mk_mem_edges_iff_exists.mp he
    let i : Fin (q.length+1) := ⟨k,by omega⟩
    let j : Fin (q.length+1) := ⟨k+1,by omega⟩
    have z : s((x,u),(x,v)) = s((x,q.getVert i.val),(x,q.getVert j.val)) := by
      exact congrArg (Sym2.map (fun w : W => (x,w))) h.symm
    rw [if_pos he,z]
    simp_rw [connector_at p q hq _ x i j rfl]
    rw [Fintype.sum_bool]
    by_cases yi : i.val%2=0 <;>
      simp [turnCol,yi,flip,endpointWeight,Nat.add_comm]
  · have no (r : Bool) : ¬connectorEdge p q r s((x,u),(x,v)) := fun h => he (connector_mem p q r h)
    simp [he,no]

section Counts
variable (p : G.Walk a b) (q : H.Walk c d) (hp : p.IsHamiltonian) (hq : q.IsHamiltonian)
    (odd : Odd (p.length+1)) (σ : Equiv.Perm W) (move : ∀ v,H.Adj v (σ v))
    {s t : Bool → V×W} (w : ∀ r,(strongProd G H).Walk (s r) (t r))
    (ham : ∀ r,(w r).IsHamiltonian)
    (supp : ∀ r,(w r).support=List.ofFn (traversal p q hp hq σ r))

include hp hq odd move ham supp in
theorem rows (x y : V) (u : W) (xy : G.Adj x y) :
    (∑ r : Bool,(w r).edges.count s((x,u),(y,u)))=0 := by
  classical
  have absent (r : Bool) : s((x,u),(y,u))∉(w r).edges := by
    rw [edges_iff p q hp hq odd σ r _ (supp r),row_iff p hp odd]
    rintro (⟨_,hu⟩|h)
    · have := (move u).ne.symm; split at hu <;> contradiction
    · exact xy.ne (connector_same p q r h)
  simp_rw [CartesianCoverage.hamiltonian_edge_count _ (ham _) _]
  simp [absent]

include hp hq odd move ham supp in
theorem cols (x : V) (u v : W) (_uv : H.Adj u v) :
    (∑ r : Bool,(w r).edges.count s((x,u),(x,v)))=
      if s(u,v)∈q.edges then endpointWeight x a b else 0 := by
  classical
  have absent : s(x,x)∉p.edges := fun he => G.loopless.irrefl x (p.edges_subset_edgeSet he)
  have spec (r : Bool) : s((x,u),(x,v))∈(w r).edges ↔ connectorEdge p q r s((x,u),(x,v)) := by
    rw [edges_iff p q hp hq odd σ r _ (supp r),row_iff p hp odd]
    simp [absent]
  simp_rw [CartesianCoverage.hamiltonian_edge_count _ (ham _) _,spec]
  exact connector_count p q hq x u v

include hp hq odd move ham supp in
theorem diag (x y : V) (u v : W) (xy : G.Adj x y) (_uv : H.Adj u v) :
    (∑ r : Bool,(w r).edges.count s((x,u),(y,v)))=
      if s(x,y)∈p.edges then (if (if (rank p hp x).val%2=0 then σ u=v else σ v=u) then 2 else 0)
      else 0 := by
  classical
  have spec (r : Bool) : s((x,u),(y,v))∈(w r).edges ↔ s(x,y)∈p.edges ∧
      (if (rank p hp x).val%2=0 then σ u=v else σ v=u) := by
    rw [edges_iff p q hp hq odd σ r _ (supp r),row_iff p hp odd]
    simp only [or_iff_left_iff_imp]
    exact fun h => (xy.ne (connector_same p q r h)).elim
  simp_rw [CartesianCoverage.hamiltonian_edge_count _ (ham _) _,spec]
  rw [Fintype.sum_bool]
  split_ifs <;> simp_all
end Counts

#print axioms rows
#print axioms cols
#print axioms diag
end GillibertFairTraversal.StrongSnake.OddShear