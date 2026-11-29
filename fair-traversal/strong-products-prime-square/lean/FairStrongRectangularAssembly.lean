import FairStrongRectangularPairs
import FairStrongRectangularWeights
namespace GillibertFairTraversal.StrongSnake.Rectangular
open SimpleGraph Finset CartesianCoverage CartesianTraversal

structure Profile {V W : Type} [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W) (r c d : ℕ) where
  I : Type
  finite : Fintype I
  inhabited : Nonempty I
  a : I → V × W
  b : I → V × W
  P : ∀ i,(strongProd G H).Walk (a i) (b i)
  ham : ∀ i,(P i).IsHamiltonian
  row : ∀ u x y, G.Adj x y → ∑ i,(P i).edges.count s((x,u),(y,u))=r
  col : ∀ x u v, H.Adj u v → ∑ i,(P i).edges.count s((x,u),(x,v))=c
  diag : ∀ x y u v,G.Adj x y → H.Adj u v → ∑ i,(P i).edges.count s((x,u),(y,v))=d

attribute [instance] Profile.finite Profile.inhabited

theorem mixed {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {r₁ c₁ d₁ r₂ c₂ d₂ r₃ c₃ d₃ : ℕ}
    (A : Profile G H r₁ c₁ d₁) (B : Profile G H r₂ c₂ d₂) (C : Profile G H r₃ c₃ d₃)
    (a b c k : ℕ) (hc : 0<c) (hk : 0<k) (hr : a*r₁+b*r₂+c*r₃=k)
    (hcol : a*c₁+b*c₂+c*c₃=k) (hd : a*d₁+b*d₂+c*d₃=k) : Fair (strongProd G H) := by
  classical
  let I := (A.I ⊕ B.I) ⊕ C.I
  let s : I → V × W := Sum.elim (Sum.elim A.a B.a) C.a
  let t : I → V × W := Sum.elim (Sum.elim A.b B.b) C.b
  let P : ∀ i,(strongProd G H).Walk (s i) (t i) := fun i => match i with
    | .inl (.inl j) => A.P j
    | .inl (.inr j) => B.P j
    | .inr j => C.P j
  let w : I → ℕ := Sum.elim (Sum.elim (fun _ => a) (fun _ => b)) (fun _ => c)
  have splitSum (e : Sym2 (V×W)) : (∑ i,w i*(P i).edges.count e) =
      a*(∑ i,(A.P i).edges.count e)+b*(∑ i,(B.P i).edges.count e)+c*(∑ i,(C.P i).edges.count e) := by
    dsimp only [I]
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp [w,P,Finset.mul_sum]
    rfl
  apply fair_of_three_direction_counts G H s t P _ w ⟨.inr (Classical.choice C.inhabited),hc⟩ k hk
  · intro u x y h; rw [splitSum,A.row _ _ _ h,B.row _ _ _ h,C.row _ _ _ h,hr]
  · intro x u v h; rw [splitSum,A.col _ _ _ h,B.col _ _ _ h,C.col _ _ _ h,hcol]
  · intro x y u v h h'; rw [splitSum,A.diag _ _ _ _ h h',B.diag _ _ _ _ h h',C.diag _ _ _ _ h h',hd]
  · rintro ((i|i)|i)
    · exact A.ham i
    · exact B.ham i
    · exact C.ham i

theorem from_box {V W J : Type} [DecidableEq V] [DecidableEq W] [Fintype J] [Nonempty J]
    {G : SimpleGraph V} {H : SimpleGraph W} (a b : J→V×W)
    (P : ∀ i,(G.boxProd H).Walk (a i) (b i)) (ham : ∀ i,(P i).IsHamiltonian)
    (r c : ℕ)
    (row : ∀ u e, e∈G.edgeSet → ∑ i,(P i).edges.count (rowEdge u e)=r)
    (col : ∀ x e, e∈H.edgeSet → ∑ i,(P i).edges.count (columnEdge x e)=c) : Nonempty (Profile G H r c 0) := by
  classical
  have sub : G.boxProd H ≤ strongProd G H := by
    intro p q h
    rcases h with h|⟨h,h'⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h',h⟩)
  refine ⟨⟨J,inferInstance,inferInstance,a,b,fun i => (P i).mapLe sub,?_,?_,?_,?_⟩⟩
  · intro i v; rw [Walk.support_mapLe_eq_support]; exact ham i v
  · intro u x y h
    simp only [Walk.edges_mapLe_eq_edges]
    exact row u s(x,y) (by simpa using h)
  · intro x u v h
    simp only [Walk.edges_mapLe_eq_edges]
    exact col x s(u,v) (by simpa using h)
  · intro x y u v h h'
    apply Finset.sum_eq_zero
    intro i _
    rw [Walk.edges_mapLe_eq_edges,List.count_eq_zero]
    intro hh
    have he := (P i).edges_subset_edgeSet hh
    change (G.Adj x y ∧ u=v) ∨ (H.Adj u v ∧ x=y) at he
    rcases he with z|z
    · exact h'.ne z.2
    · exact h.ne z.2

theorem sum_edge_counts {V : Type} [DecidableEq V] {G : SimpleGraph V} {r : ℕ}
    {a b : Fin r → V} (p : ∀ i,G.Walk (a i) (b i)) (hp : ∀ i,(p i).IsHamiltonian)
    (e : Sym2 V) :
    (∑ i,(p i).edges.count e) = (Finset.univ.filter fun i => e ∈ (p i).edges).card := by
  simp_rw [hamiltonian_edge_count _ (hp _) _]
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter]

theorem fair_rectangular
    {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (d e : ℕ) (regG : ∀ x,G.degree x=d) (regH : ∀ y,H.degree y=e)
    (hn : 2 ≤ Fintype.card V) (hm : 2 ≤ Fintype.card W) (fg : Fair G) (fh : Fair H) :
    let x:=Fintype.card V-1
    let y:=Fintype.card W-1
    x*(d+e+d*e)≤(x*y+x+y)*d → y*(d+e+d*e)≤(x*y+x+y)*e → Fair (strongProd G H) := by
  intro xN yN ha hb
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
  obtain ⟨α,β,γ,K,hγ,hK,hrow,hcol,hdiag⟩ := actual_weights _ _ d e r s k l t u
    (show 0<Fintype.card V-1 by omega) (show 0<Fintype.card W-1 by omega)
    hd he hk hl ht hu hR hS ha hb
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
  let F (i : Fin r) (j : Fin s) := Classical.choice (pair_snakes G H (P i) (Q j) (hP i) (hQ j))
  let I := (Fin r × Fin s) × (Fin 2 × Bool)
  apply mixed A B (r₃:=2*u*k) (c₃:=2*t*l) (d₃:=2*k*l) _ α β γ K hγ hK hrow hcol (by simpa using hdiag)
  refine ⟨I,inferInstance,inferInstance,fun z => (F z.1.1 z.1.2).start z.2,
    fun z => (F z.1.1 z.1.2).finish z.2,fun z => (F z.1.1 z.1.2).walk z.2,fun z => (F _ _).ham z.2,?_,?_,?_⟩
  · intro y x z h
    exact sum_axial_rows P c f s(x,z) y k u (cP _ (by simpa using h)) (endsQ y) _ (fun i j => (F i j).row _ _ _ h)
  · intro x y z h
    exact sum_axial_cols a b Q x s(y,z) t l (endsP x) (cQ _ (by simpa using h)) _ (fun i j => (F i j).col _ _ _ h)
  · intro x y u v h h'
    have c₁ := cP s(x,y) (by simpa using h)
    have c₂ := cQ s(u,v) (by simpa using h')
    dsimp only [I]
    rw [Fintype.sum_prod_type]
    simp_rw [PairSnakes.diag _ _ _ _ _ h h']
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_ite_irrel]
    simp [Finset.sum_ite,c₁,c₂,Nat.mul_comm,Nat.mul_left_comm]

#print axioms fair_rectangular

end GillibertFairTraversal.StrongSnake.Rectangular
