import FairStrongRectangularAssembly
import FairStrongOddRectangularWeights
namespace GillibertFairTraversal.StrongSnake.Rectangular
open SimpleGraph Finset CartesianCoverage CartesianTraversal

structure OddPair {V W : Type} [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    (e : ℕ) {a b : V} {c f : W} (p : G.Walk a b) (q : H.Walk c f) where
  start : Fin e × Bool → V × W
  finish : Fin e × Bool → V × W
  walk : ∀ j,(strongProd G H).Walk (start j) (finish j)
  ham : ∀ j,(walk j).IsHamiltonian
  row : ∀ u x y,G.Adj x y → ∑ j,(walk j).edges.count s((x,u),(y,u))=0
  col : ∀ x u v,H.Adj u v → ∑ j,(walk j).edges.count s((x,u),(x,v))=
    if s(u,v)∈q.edges then e*endpointWeight x a b else 0
  diag : ∀ x y u v,G.Adj x y → H.Adj u v → ∑ j,(walk j).edges.count s((x,u),(y,v))=
    if s(x,y)∈p.edges then 2 else 0

theorem fair_of_odd_pair_profiles
    {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (d e : ℕ) (regG : ∀ x,G.degree x=d) (regH : ∀ y,H.degree y=e)
    (hn : 2 ≤ Fintype.card V) (hm : 2 ≤ Fintype.card W) (fg : Fair G) (fh : Fair H)
    (make : ∀ {a b c f} (p : G.Walk a b) (q : H.Walk c f), p.IsHamiltonian → q.IsHamiltonian →
      Nonempty (OddPair G H e p q)) :
    let x:=Fintype.card V-1
    let y:=Fintype.card W-1
    y*(d+e+d*e)≤(x*y+x+y)*e → Fair (strongProd G H) := by
  intro xN yN hb
  obtain ⟨r,k,hr,hk,a,b,P,hP,cP⟩ := fg
  obtain ⟨s,l,hs,hl,c,f,Q,hQ,cQ⟩ := fh
  let : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  let : Nonempty (Fin s) := ⟨⟨0,hs⟩⟩
  obtain ⟨t,_,nP,hR,ht,endsP⟩ := exists_uniform_endpoint_count_of_fair_regular_family
    G d r k hn regG a b P hP cP
  obtain ⟨u,_,nQ,hS,hu,endsQ⟩ := exists_uniform_endpoint_count_of_fair_regular_family
    H e s l hm regH c f Q hQ cQ
  have hdn := G.degree_lt_card_verts (a ⟨0,hr⟩)
  have hem := H.degree_lt_card_verts (c ⟨0,hs⟩)
  rw [regG] at hdn
  rw [regH] at hem
  have hd : 0<d := by
    by_contra! hz
    have hp := Nat.mul_pos (Nat.mul_pos (by decide : 0<2) hr) (show 0<Fintype.card V-1 by omega)
    simp_all
  have he : 0<e := by
    by_contra! hz
    have hp := Nat.mul_pos (Nat.mul_pos (by decide : 0<2) hs) (show 0<Fintype.card W-1 by omega)
    simp_all
  obtain ⟨α,β,γ,K,hγ,hK,hrow,hcol,hdiag⟩ := odd_actual_weights _ _ d e r s k l t u
    (show 0<Fintype.card V-1 by omega) (show 0<Fintype.card W-1 by omega)
    hd he (by omega) hs hk ht hu hR hS hb
  let S := snakeFamily P Q
  let T := snakeFamily Q P
  obtain ⟨A⟩ := from_box (fun i => (S i).1) (fun i => (S i).2.1)
    (fun i => (S i).2.2) (snakeFamily_ham P Q hP hQ) (2*s*k) (t*l)
    (by intro y edge h; simp_rw [row_edge_count]; exact snakeFamily_rows P Q y edge k hQ ((sum_edge_counts P hP edge).trans (cP edge h)))
    (by intro x edge h; simp_rw [column_edge_count]; exact snakeFamily_columns P Q x edge t l (endsP x) ((sum_edge_counts Q hQ edge).trans (cQ edge h)))
  obtain ⟨B⟩ := from_box (fun i => (T i).1.swap) (fun i => (T i).2.1.swap)
    (fun i => swapWalk (T i).2.2) (fun i => swapWalk_isHamiltonian (snakeFamily_ham Q P hQ hP i))
    (u*k) (2*r*l)
    (by intro y edge h; simp_rw [row_edge_count,swapWalk_inRow_count]; exact snakeFamily_columns Q P y edge u k (endsQ y) ((sum_edge_counts P hP edge).trans (cP edge h)))
    (by intro x edge h; simp_rw [column_edge_count,swapWalk_inColumn_count]; exact snakeFamily_rows Q P x edge l hP ((sum_edge_counts Q hQ edge).trans (cQ edge h)))

  let F (i : Fin r) (j : Fin s) := Classical.choice (make (P i) (Q j) (hP i) (hQ j))
  let I := (Fin r × Fin s) × (Fin e × Bool)
  let : Nonempty (Fin e) := ⟨⟨0,he⟩⟩
  apply mixed A B (r₃:=0) (c₃:=e*t*l) (d₃:=2*s*k) _ α β γ K hγ hK (by simpa using hrow) hcol (by simpa using hdiag)
  refine ⟨I,inferInstance,inferInstance,fun z => (F z.1.1 z.1.2).start z.2,
    fun z => (F z.1.1 z.1.2).finish z.2,fun z => (F z.1.1 z.1.2).walk z.2,fun z => (F _ _).ham z.2,?_,?_,?_⟩
  · intro u x y h
    dsimp only [I]
    simp only [Fintype.sum_prod_type, OddPair.row _ _ _ _ h,Finset.sum_const_zero]
  · intro x u v h
    have cov := cQ s(u,v) (by simpa using h)
    have ends : ∑ i,endpointWeight x (a i) (b i) = t := endsP x
    dsimp only [I]
    rw [Fintype.sum_prod_type]
    simp_rw [OddPair.col _ _ _ _ h]
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    simp_rw [Finset.sum_ite_irrel,←Finset.mul_sum]
    simp [ends,Finset.sum_ite,cov,Nat.mul_comm,Nat.mul_left_comm]
  · intro x y u v h h'
    have cov := cP s(x,y) (by simpa using h)
    dsimp only [I]
    rw [Fintype.sum_prod_type]
    simp_rw [OddPair.diag _ _ _ _ _ h h']
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp [Finset.sum_ite,cov,Nat.mul_comm,Nat.mul_left_comm]

#print axioms fair_of_odd_pair_profiles
end GillibertFairTraversal.StrongSnake.Rectangular