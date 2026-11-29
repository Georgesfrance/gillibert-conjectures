import FairCartesianColumnCounts
import NaturalWeightedHamiltonianFamily

namespace GillibertFairTraversal.CartesianCoverage
open SimpleGraph CartesianTraversal
set_option backward.isDefEq.respectTransparency false

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

def rowEdge (y : W) (e : Sym2 V) : Sym2 (V×W) := e.map (fun x => (x,y))
def columnEdge (x : V) (e : Sym2 W) : Sym2 (V×W) := e.map (fun y => (x,y))

theorem row_edge_eq_iff (z t : V×W) (y : W) (e : Sym2 V) :
    s(z,t)=rowEdge y e ↔ z.2=y ∧ t.2=y ∧ s(z.1,t.1)=e := by
  refine Sym2.inductionOn e ?_
  intro a b
  simp only [rowEdge,Sym2.map_mk,Sym2.eq_iff,Prod.ext_iff]
  aesop

theorem column_edge_eq_iff (z t : V×W) (x : V) (e : Sym2 W) :
    s(z,t)=columnEdge x e ↔ z.1=x ∧ t.1=x ∧ s(z.2,t.2)=e := by
  refine Sym2.inductionOn e ?_
  intro a b
  simp only [columnEdge,Sym2.map_mk,Sym2.eq_iff,Prod.ext_iff]
  aesop

theorem row_edge_count [DecidableEq V] [DecidableEq W]
    {a b : V×W} (p : (G.boxProd H).Walk a b) (y : W) (e : Sym2 V) :
    p.edges.count (rowEdge y e)=p.darts.countP (inRow y e) := by
  rw [Walk.edges_eq_map_darts,List.count_eq_countP,List.countP_map]
  congr 1
  funext d
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,beq_iff_eq,inRow,decide_eq_true_eq,Dart.edge]
  exact row_edge_eq_iff d.fst d.snd y e

theorem column_edge_count [DecidableEq V] [DecidableEq W]
    {a b : V×W} (p : (G.boxProd H).Walk a b) (x : V) (e : Sym2 W) :
    p.edges.count (columnEdge x e)=p.darts.countP (inColumn x e) := by
  rw [Walk.edges_eq_map_darts,List.count_eq_countP,List.countP_map]
  congr 1
  funext d
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,beq_iff_eq,inColumn,decide_eq_true_eq,Dart.edge]
  exact column_edge_eq_iff d.fst d.snd x e

theorem hamiltonian_edge_count [DecidableEq V] {a b : V}
    (p : G.Walk a b) (hp : p.IsHamiltonian) (e : Sym2 V) :
    p.edges.count e=if e ∈ p.edges then 1 else 0 := by
  split_ifs with he
  · exact hp.isPath.isTrail.count_edges_eq_one he
  · exact List.count_eq_zero.mpr he

theorem weighted_mem_eq_mul_count [DecidableEq V] {a b : V}
    (p : G.Walk a b) (hp : p.IsHamiltonian) (e : Sym2 V) (w : ℕ) :
    (if e ∈ p.edges then w else 0)=w*p.edges.count e := by
  rw [hamiltonian_edge_count p hp e]
  split_ifs <;> simp

theorem box_edge_row_or_column (edge : Sym2 (V×W))
    (he : edge ∈ (G.boxProd H).edgeSet) :
    (∃ y e,e ∈ G.edgeSet ∧ edge=rowEdge y e) ∨
    (∃ x e,e ∈ H.edgeSet ∧ edge=columnEdge x e) := by
  revert he
  refine Sym2.inductionOn edge ?_
  rintro ⟨a,u⟩ ⟨b,v⟩ he
  have hh : (G.boxProd H).Adj (a,u) (b,v) := by simpa using he
  rcases hh with ⟨hab,huv⟩ | ⟨huv,hab⟩
  · change u=v at huv
    subst v
    exact Or.inl ⟨u,s(a,b),by simpa using hab,rfl⟩
  · change a=b at hab
    subst b
    exact Or.inr ⟨a,s(u,v),by simpa using huv,rfl⟩

/-- Mix two families of actual Hamilton paths whose real edge counts are
constant in each Cartesian direction. No orbit action is assumed. -/
theorem fair_of_two_cartesian_count_families
    {V W I J : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [Fintype I] [Fintype J] [Nonempty I]
    (G : SimpleGraph V) (H : SimpleGraph W)
    (aP bP : I → V×W) (aQ bQ : J → V×W)
    (P : ∀ i,(G.boxProd H).Walk (aP i) (bP i))
    (Q : ∀ i,(G.boxProd H).Walk (aQ i) (bQ i))
    (hP : ∀ i,(P i).IsHamiltonian) (hQ : ∀ i,(Q i).IsHamiltonian)
    (pRow pColumn qRow qColumn α β k : ℕ)
    (hα : 0<α) (hk : 0<k)
    (hPR : ∀ y e,e ∈ G.edgeSet → ∑ i,(P i).edges.count (rowEdge y e)=pRow)
    (hPC : ∀ x e,e ∈ H.edgeSet → ∑ i,(P i).edges.count (columnEdge x e)=pColumn)
    (hQR : ∀ y e,e ∈ G.edgeSet → ∑ i,(Q i).edges.count (rowEdge y e)=qRow)
    (hQC : ∀ x e,e ∈ H.edgeSet → ∑ i,(Q i).edges.count (columnEdge x e)=qColumn)
    (hR : α*pRow+β*qRow=k) (hC : α*pColumn+β*qColumn=k) :
    Fair (G.boxProd H) := by
  classical
  let A : I⊕J → V×W := Sum.elim aP aQ
  let B : I⊕J → V×W := Sum.elim bP bQ
  let R : ∀ i : I⊕J,(G.boxProd H).Walk (A i) (B i) := fun i =>
    match i with
    | .inl i => P i
    | .inr i => Q i
  have hHam : ∀ i,(R i).IsHamiltonian := by
    intro i
    cases i with
    | inl i => exact hP i
    | inr i => exact hQ i
  let weights : I⊕J → ℕ := Sum.elim (fun _ => α) (fun _ => β)
  apply fair_of_natural_weighted_hamiltonian_family (G.boxProd H) A B R hHam
    weights ⟨Sum.inl (Classical.choice ‹Nonempty I›),hα⟩ k hk
  intro edge he
  rw [Fintype.sum_sum_type]
  change (∑ i : I,if edge ∈ (P i).edges then α else 0)+
    (∑ i : J,if edge ∈ (Q i).edges then β else 0)=k
  simp_rw [weighted_mem_eq_mul_count _ (hP _) edge α,
    weighted_mem_eq_mul_count _ (hQ _) edge β]
  rw [← Finset.mul_sum,← Finset.mul_sum]
  rcases box_edge_row_or_column edge he with ⟨y,e,hge,rfl⟩ | ⟨x,e,hhe,rfl⟩
  · rw [hPR y e hge,hQR y e hge,hR]
  · rw [hPC x e hhe,hQC x e hhe,hC]

theorem fair_of_two_cartesian_incidence_families
    {V W I J : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [Fintype I] [Fintype J] [Nonempty I]
    (G : SimpleGraph V) (H : SimpleGraph W)
    (P : I → Σ a,Σ b,(G.boxProd H).Walk a b)
    (Q : J → Σ a,Σ b,(G.boxProd H).Walk a b)
    (hP : ∀ i,(P i).2.2.IsHamiltonian) (hQ : ∀ i,(Q i).2.2.IsHamiltonian)
    (pRow pColumn qRow qColumn α β k : ℕ)
    (hα : 0<α) (hk : 0<k)
    (hPR : ∀ y e,e ∈ G.edgeSet → ∑ i,(P i).2.2.darts.countP (inRow y e)=pRow)
    (hPC : ∀ x e,e ∈ H.edgeSet → ∑ i,(P i).2.2.darts.countP (inColumn x e)=pColumn)
    (hQR : ∀ y e,e ∈ G.edgeSet → ∑ i,(Q i).2.2.darts.countP (inRow y e)=qRow)
    (hQC : ∀ x e,e ∈ H.edgeSet → ∑ i,(Q i).2.2.darts.countP (inColumn x e)=qColumn)
    (hR : α*pRow+β*qRow=k) (hC : α*pColumn+β*qColumn=k) :
    Fair (G.boxProd H) := by
  apply fair_of_two_cartesian_count_families G H
    (fun i => (P i).1) (fun i => (P i).2.1)
    (fun i => (Q i).1) (fun i => (Q i).2.1)
    (fun i => (P i).2.2) (fun i => (Q i).2.2)
    hP hQ pRow pColumn qRow qColumn α β k hα hk
    ?_ ?_ ?_ ?_ hR hC
  · intro y e he
    simpa only [row_edge_count] using hPR y e he
  · intro x e he
    simpa only [column_edge_count] using hPC x e he
  · intro y e he
    simpa only [row_edge_count] using hQR y e he
  · intro x e he
    simpa only [column_edge_count] using hQC x e he

#print axioms row_edge_count
#print axioms column_edge_count
#print axioms hamiltonian_edge_count
#print axioms fair_of_two_cartesian_count_families
#print axioms fair_of_two_cartesian_incidence_families
end GillibertFairTraversal.CartesianCoverage
