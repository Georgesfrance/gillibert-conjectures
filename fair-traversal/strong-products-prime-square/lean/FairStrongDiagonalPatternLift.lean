import FairStrongFactorDiagonals

namespace GillibertFairTraversal.StrongSnake
open SimpleGraph Finset

private theorem rankEdges_coordinates {V : Type} [DecidableEq V] {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hp : p.IsHamiltonian) (x z : Fin (p.length+1)) (phase : Bool) :
    s(pathHom p x,pathHom p z)∈rankEdges p phase ↔
      (x.val+1=z.val ∧ decide (x.val%2=1)=phase) ∨
      (z.val+1=x.val ∧ decide (z.val%2=1)=phase) := by
  have inj := (pathHom_bijective p hp).injective
  have edge (r : Fin p.edges.length) : p.edges.get r =
      s(pathHom p ⟨r.val,by have := r.isLt; have := p.length_edges; omega⟩,
        pathHom p ⟨r.val+1,by have := r.isLt; have := p.length_edges; omega⟩) := Walk.getElem_edges r.isLt
  constructor
  · intro h
    obtain ⟨r,mem,eq⟩ := mem_image.mp h
    have selected := (mem_filter.mp mem).2
    rw [edge,Sym2.eq_iff] at eq
    rcases eq with h|h
    · have l := congrArg Fin.val (inj h.1)
      have u := congrArg Fin.val (inj h.2)
      exact Or.inl ⟨l ▸ u,l ▸ selected⟩
    · have l := congrArg Fin.val (inj h.1)
      have u := congrArg Fin.val (inj h.2)
      exact Or.inr ⟨l ▸ u,l ▸ selected⟩
  · rintro (⟨xz,phase⟩|⟨zx,phase⟩)
    · let r : Fin p.edges.length := ⟨x.val,by rw [Walk.length_edges]; omega⟩
      refine mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,phase⟩,?_⟩
      rw [edge]
      congr 2; exact Fin.ext xz
    · let r : Fin p.edges.length := ⟨z.val,by rw [Walk.length_edges]; omega⟩
      refine mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,phase⟩,?_⟩
      rw [edge,show s(pathHom p x,pathHom p z)=s(pathHom p z,pathHom p x) from Sym2.eq_swap]
      congr 2; exact Fin.ext zx

private theorem coordinate_edge_iff {V : Type} [DecidableEq V] {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hp : p.IsHamiltonian) (x z : Fin (p.length+1)) :
    s(pathHom p x,pathHom p z)∈p.edges ↔ AdjacentRank x z := by
  constructor
  · intro h
    obtain ⟨phase,selected,_⟩ := (rankEdges_partition p hp.isPath.isTrail _).mpr h
    exact ((rankEdges_coordinates p hp x z phase).mp selected).imp And.left And.left
  · rintro (xz|zx)
    · have h := (rankEdges_coordinates p hp x z (decide (x.val%2=1))).mpr (Or.inl ⟨xz,rfl⟩)
      obtain ⟨r,_,e⟩ := mem_image.mp h
      exact e ▸ List.get_mem _ _
    · have h := (rankEdges_coordinates p hp x z (decide (z.val%2=1))).mpr (Or.inr ⟨zx,rfl⟩)
      obtain ⟨r,_,e⟩ := mem_image.mp h
      exact e ▸ List.get_mem _ _

private theorem rank_phase (p : Fin 2) (y : ℕ) : decide (y%2=1)=decide (p.val=1) ↔ y%2=p.val := by
  fin_cases p <;> simp

theorem factor_snake_diagonal_pattern {V W : Type} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {a b : V} {c d : W}
    (p : G.Walk a b) (q : H.Walk c d) (hp : p.IsHamiltonian) (hq : q.IsHamiltonian)
    (phase : Fin 2) (rev : Bool) :
    ∃ u v,∃ w : (strongProd G H).Walk u v,w.IsHamiltonian ∧
      w.support = (List.ofFn (snakeOrder (p.length+1) (q.length+1) phase rev)).map
        (fun z=>(p.getVert z.1.val,q.getVert z.2.val)) ∧
      ∀ z : Sym2 (V×W),¬(z.map Prod.fst).IsDiag → ¬(z.map Prod.snd).IsDiag →
        (z∈w.edges ↔ diagonalPattern p q (decide (phase.val=1)) z) := by
  let K := strongProd (pathGraph (p.length+1)) (pathGraph (q.length+1))
  obtain ⟨a,b,s,hs,list⟩ := snake_hamiltonian K (fun h=>Or.inl ⟨h,rfl⟩)
    (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h k=>Or.inr (Or.inr ⟨h,k⟩))
    (Nat.succ_pos _) (Nat.succ_pos _) phase rev
  let f := strongHom (pathHom p) (pathHom q)
  have hf : Function.Bijective f := (pathHom_bijective p hp).prodMap (pathHom_bijective q hq)
  refine ⟨f a,f b,s.map f,hs.map f hf,by rw [Walk.support_map,list]; rfl,?_⟩
  intro z
  induction z using Sym2.ind with
  | _ a b =>
    obtain ⟨⟨x,y⟩,rfl⟩ := hf.surjective a
    obtain ⟨⟨t,r⟩,rfl⟩ := hf.surjective b
    have lift : s(f (x,y),f (t,r))∈(s.map f).edges ↔ s((x,y),(t,r))∈s.edges := by
      rw [Walk.edges_map,List.mem_map]
      constructor
      · rintro ⟨e,he,eq⟩
        have ee : e=s((x,y),(t,r)) := Sym2.map.injective hf.injective eq
        rwa [←ee]
      · exact fun h=>⟨_,h,rfl⟩
    intro hx hy
    have X : x≠t := fun e=>hx (by subst t; rfl)
    have Y : y≠r := fun e=>hy (by subst r; rfl)
    rw [lift,diagonalPattern_iff]
    change _ ↔ s(pathHom p x,pathHom p t)∈p.edges ∧ s(pathHom q y,pathHom q r)∈rankEdges q _
    rw [coordinate_edge_iff p hp,rankEdges_coordinates q hq,rank_phase,rank_phase]
    have test (adj : AdjacentRank x t) :
        (y.val+1=r.val → (s((x,y),(t,r))∈s.edges ↔ y.val%2=phase.val)) ∧
        (r.val+1=y.val → (s((x,y),(t,r))∈s.edges ↔ r.val%2=phase.val)) :=
      ⟨fun yr=>(diagonal_walk_edges_iff s phase rev list adj yr).1,
       fun ry=>(diagonal_walk_edges_iff s phase rev list adj ry).2⟩
    constructor
    · intro used
      have k : K.Adj (x,y) (t,r) := s.edges_subset_edgeSet used
      change (_ ∧ y=r) ∨ (x=t ∧ _) ∨ ((pathGraph _).Adj x t ∧ (pathGraph _).Adj y r) at k
      obtain ⟨xt,yr⟩ := (k.resolve_left (fun h=>Y h.2)).resolve_left (fun h=>X h.1)
      have adj : AdjacentRank x t := pathGraph_adj.mp xt
      refine ⟨adj,?_⟩
      rcases pathGraph_adj.mp yr with h|h
      · exact Or.inl ⟨h,((test adj).1 h).mp used⟩
      · exact Or.inr ⟨h,((test adj).2 h).mp used⟩
    · rintro ⟨adj,h|h⟩
      · exact ((test adj).1 h.1).mpr h.2
      · exact ((test adj).2 h.1).mpr h.2


def boolPhase (b : Bool) : Fin 2 := if b then 1 else 0

theorem actual_diagonal_family {V W I J : Type} [DecidableEq V] [DecidableEq W]
    [Fintype I] [Fintype J] {G : SimpleGraph V} {H : SimpleGraph W}
    (a b : I → V) (c d : J → W) (P : ∀i,G.Walk (a i) (b i)) (Q : ∀j,H.Walk (c j) (d j))
    (hp : ∀i,(P i).IsHamiltonian) (hq : ∀j,(Q j).IsHamiltonian) (rev : Bool) (k l : ℕ)
    (first : ∀ e ∈ G.edgeSet,(univ.filter fun i=>e∈(P i).edges).card=k)
    (second : ∀ e ∈ H.edgeSet,(univ.filter fun j=>e∈(Q j).edges).card=l) :
    ∃ a' b' : (I×J)×Bool→V×W,∃ w : ∀t,(strongProd G H).Walk (a' t) (b' t),
      (∀ t,(w t).IsHamiltonian) ∧ (∀ t,(w t).support=
        (List.ofFn (snakeOrder ((P t.1.1).length+1) ((Q t.1.2).length+1) (boolPhase t.2) rev)).map
          (fun z=>((P t.1.1).getVert z.1.val,(Q t.1.2).getVert z.2.val))) ∧
      ∀ z : Sym2 (V×W),z.map Prod.fst∈G.edgeSet → z.map Prod.snd∈H.edgeSet →
        (univ.filter fun t=>z∈(w t).edges).card=k*l := by
  classical
  choose a' b' w ham supp hits using fun t : (I×J)×Bool=>
    factor_snake_diagonal_pattern (P t.1.1) (Q t.1.2) (hp _) (hq _) (boolPhase t.2) rev
  refine ⟨a',b',w,ham,supp,?_⟩
  intro z he hf
  obtain ⟨T,spec,card⟩ := fair_factor_diagonal_multiplicity a b c d P Q (fun j=>(hq j).isPath.isTrail) k l first second z he hf
  have real : univ.filter (fun t=>z∈(w t).edges)=T := by
    ext ⟨⟨i,j⟩,phase⟩
    simp only [mem_filter,mem_univ,true_and,spec]
    have h := hits ((i,j),phase) z (G.not_isDiag_of_mem_edgeSet he) (H.not_isDiag_of_mem_edgeSet hf)
    cases phase <;> exact h
  rwa [real]


theorem diagonal_pattern_of_support {V W : Type} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {a b : V} {c d : W}
    (p : G.Walk a b) (q : H.Walk c d) (hp : p.IsHamiltonian) (hq : q.IsHamiltonian)
    (phase : Fin 2) (rev : Bool) {u v : V×W} (w : (strongProd G H).Walk u v)
    (supp : w.support = (List.ofFn (snakeOrder (p.length+1) (q.length+1) phase rev)).map
        (fun z=>(p.getVert z.1.val,q.getVert z.2.val)))
    (z : Sym2 (V×W)) (hx : ¬(z.map Prod.fst).IsDiag) (hy : ¬(z.map Prod.snd).IsDiag) :
    z∈w.edges ↔ diagonalPattern p q (decide (phase.val=1)) z := by
  obtain ⟨a,b,t,_,hs,spec⟩ := factor_snake_diagonal_pattern p q hp hq phase rev
  have eq : w.edges=t.edges := by rw [Walk.edges_eq_zipWith_support,Walk.edges_eq_zipWith_support,supp,hs]
  rw [eq]; exact spec z hx hy

theorem four_snake_diagonal_count {V W : Type} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {a b : V} {c d : W}
    (p : G.Walk a b) (q : H.Walk c d) (hp : p.IsHamiltonian) (hq : q.IsHamiltonian)
    {u v : Fin 2 × Bool→V×W} (w : ∀i,(strongProd G H).Walk (u i) (v i))
    (supp : ∀i,(w i).support = (List.ofFn (snakeOrder (p.length+1) (q.length+1) i.1 i.2)).map
        (fun z=>(p.getVert z.1.val,q.getVert z.2.val)))
    (z : Sym2 (V×W)) (hx : ¬(z.map Prod.fst).IsDiag) (hy : ¬(z.map Prod.snd).IsDiag) :
    (∑ i : Fin 2×Bool,if z∈(w i).edges then 1 else 0) =
        (if z.map Prod.fst∈p.edges ∧ z.map Prod.snd∈q.edges then 2 else 0 : ℕ) := by
  classical
  have spec (i : Fin 2×Bool) : z∈(w i).edges ↔ z.map Prod.fst∈p.edges ∧
      z.map Prod.snd∈rankEdges q (decide (i.1.val=1)) :=
    (diagonal_pattern_of_support p q hp hq i.1 i.2 (w i) (supp i) z hx hy).trans (diagonalPattern_iff ..)
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,Fin.sum_univ_two,spec]
  by_cases x : z.map Prod.fst∈p.edges
  · by_cases y : z.map Prod.snd∈q.edges
    · obtain ⟨phase,one,uniq⟩ := (rankEdges_partition q hq.isPath.isTrail _).mpr y
      have other : z.map Prod.snd∉rankEdges q (!phase) := fun h=>(by cases phase <;> decide : (!phase) ≠ phase) (uniq _ h)
      cases phase <;> simp_all
    · have empty (phase) : z.map Prod.snd∉rankEdges q phase := by
        intro h
        obtain ⟨r,_,eq⟩ := mem_image.mp h
        exact y (eq ▸ List.get_mem _ _)
      simp [x,y,empty]
  · simp [x]

#print axioms four_snake_diagonal_count

#print axioms actual_diagonal_family

#print axioms factor_snake_diagonal_pattern
end GillibertFairTraversal.StrongSnake