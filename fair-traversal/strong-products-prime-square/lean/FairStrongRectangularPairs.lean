import FairStrongSquareAssembly
import FairStrongSnakeTransport
import FairStrongAxialSteps
import FairStrongDiagonalPatternLift

namespace GillibertFairTraversal.StrongSnake
open SimpleGraph Finset

namespace Rectangular
structure PairSnakes {V W : Type} [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W) {a b : V} {c d : W}
    (p : G.Walk a b) (q : H.Walk c d) where
  start : Fin 2 × Bool → V × W
  finish : Fin 2 × Bool → V × W
  walk : ∀ j,(strongProd G H).Walk (start j) (finish j)
  ham : ∀ j,(walk j).IsHamiltonian
  row : ∀ u x y, G.Adj x y →
    ∑ j,(walk j).edges.count s((x,u),(y,u)) =
      if s(x,y) ∈ p.edges then 2 * endpointWeight u c d else 0
  col : ∀ x u v, H.Adj u v →
    ∑ j,(walk j).edges.count s((x,u),(x,v)) =
      if s(u,v) ∈ q.edges then 2 * endpointWeight x a b else 0
  diag : ∀ x y u v, G.Adj x y → H.Adj u v →
    ∑ j,(walk j).edges.count s((x,u),(y,v)) =
      if s(x,y) ∈ p.edges then (if s(u,v) ∈ q.edges then 2 else 0) else 0

private theorem factor_step_iff {V W : Type} [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} {a b : V} {c d : W}
    (p : G.Walk a b) (q : H.Walk c d) (hp : p.IsHamiltonian) (hq : q.IsHamiltonian)
    (phase : Fin 2) (rev : Bool) {u v : V × W} (w : (strongProd G H).Walk u v)
    (h : w.support = (List.ofFn (snakeOrder (p.length+1) (q.length+1) phase rev)).map
        (fun z => (p.getVert z.1.val,q.getVert z.2.val)))
    (A B : Fin (p.length+1) × Fin (q.length+1)) :
    s((p.getVert A.1.val,q.getVert A.2.val),(p.getVert B.1.val,q.getVert B.2.val)) ∈ w.edges ↔
      SnakeStep phase rev A B := by
  let f := Prod.map (pathHom p) (pathHom q)
  have inj : Function.Injective f := (pathHom_bijective p hp).injective.prodMap (pathHom_bijective q hq).injective
  let order := snakeOrder (p.length+1) (q.length+1) phase rev
  have hs : w.support=List.ofFn (fun i => f (order i)) := by rw [h,List.map_ofFn]; rfl
  change s(f A,f B) ∈ w.edges ↔ _
  simp only [walk_edge_of_order_iff w _ hs,inj.eq_iff,SnakeStep,order]

private theorem pair_rows_from_ranks {V W : Type} [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} {a b : V} {c d : W}
    (p : G.Walk a b) (q : H.Walk c d) (hp : p.IsHamiltonian) (hq : q.IsHamiltonian)
    {start finish : Fin 2 × Bool → V × W}
    (w : ∀ j, (strongProd G H).Walk (start j) (finish j))
    (ham : ∀ j,(w j).IsHamiltonian)
    (support : ∀ j, (w j).support =
      (List.ofFn (snakeOrder (p.length+1) (q.length+1) j.1 j.2)).map
        (fun z => (p.getVert z.1.val,q.getVert z.2.val))) :
    ∀ u x y, G.Adj x y → (∑ j,(w j).edges.count s((x,u),(y,u))) =
      if s(x,y) ∈ p.edges then 2 * endpointWeight u c d else 0 := by
  classical
  intro u x y xy
  obtain ⟨i, rfl⟩ := (pathHom_bijective p hp).surjective x
  obtain ⟨j, rfl⟩ := (pathHom_bijective p hp).surjective y
  obtain ⟨z, rfl⟩ := (pathHom_bijective q hq).surjective u
  have ne : i≠j := fun e => xy.ne (congrArg (pathHom p) e)
  change (∑ t, (w t).edges.count s((p.getVert i.val,q.getVert z.val),(p.getVert j.val,q.getVert z.val))) = _
  have eqv : s(pathHom p i,pathHom p j) ∈ p.edges ↔ AdjacentRank i j := factor_edge_at_ranks p hp i j
  dsimp only [pathHom,RelHom.coeFn_mk] at eqv ⊢
  rw [endpointWeight_rank q hq z, Fintype.sum_prod_type]
  simp_rw [CartesianCoverage.hamiltonian_edge_count _ (ham _) _,
    factor_step_iff p q hp hq _ _ _ (support _) (i,z) (j,z)]
  rw [horizontal_step_count z ne]
  by_cases h : AdjacentRank i j <;> simp [h,eqv]

private theorem pair_cols_from_ranks {V W : Type} [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} {a b : V} {c d : W}
    (p : G.Walk a b) (q : H.Walk c d) (hp : p.IsHamiltonian) (hq : q.IsHamiltonian)
    {start finish : Fin 2 × Bool → V × W}
    (w : ∀ j, (strongProd G H).Walk (start j) (finish j))
    (ham : ∀ j,(w j).IsHamiltonian)
    (support : ∀ j, (w j).support =
      (List.ofFn (snakeOrder (p.length+1) (q.length+1) j.1 j.2)).map
        (fun z => (p.getVert z.1.val,q.getVert z.2.val))) :
    ∀ x u v, H.Adj u v → (∑ j,(w j).edges.count s((x,u),(x,v))) =
      if s(u,v) ∈ q.edges then 2 * endpointWeight x a b else 0 := by
  classical
  intro x u v uv
  obtain ⟨i, rfl⟩ := (pathHom_bijective q hq).surjective u
  obtain ⟨j, rfl⟩ := (pathHom_bijective q hq).surjective v
  obtain ⟨z, rfl⟩ := (pathHom_bijective p hp).surjective x
  have ne : i≠j := fun e => uv.ne (congrArg (pathHom q) e)
  change (∑ t, (w t).edges.count s((p.getVert z.val,q.getVert i.val),(p.getVert z.val,q.getVert j.val))) = _
  have eqv : s(pathHom q i,pathHom q j) ∈ q.edges ↔ AdjacentRank i j := factor_edge_at_ranks q hq i j
  dsimp only [pathHom,RelHom.coeFn_mk] at eqv ⊢
  rw [endpointWeight_rank p hp z, Fintype.sum_prod_type]
  simp_rw [CartesianCoverage.hamiltonian_edge_count _ (ham _) _,
    factor_step_iff p q hp hq _ _ _ (support _) (z,i) (z,j)]
  rw [vertical_step_count z ne]
  by_cases h : AdjacentRank i j <;> simp [h,eqv]


/-- The same four paths simultaneously realize all three per-edge formulas. -/
theorem pair_snakes {V W : Type} [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W) {a b : V} {c d : W}
    (p : G.Walk a b) (q : H.Walk c d) (hp : p.IsHamiltonian) (hq : q.IsHamiltonian) :
    Nonempty (PairSnakes G H p q) := by
  classical
  choose start finish w ham supp using (fun t : Fin 2 × Bool =>
    factor_snake_hamiltonian p q hp hq t.1 t.2)
  refine ⟨⟨start, finish, w, ham, pair_rows_from_ranks p q hp hq w ham supp,
    pair_cols_from_ranks p q hp hq w ham supp, ?_⟩⟩
  intro x y u v xy uv
  let e := s((x,u),(y,v))
  have h := four_snake_diagonal_count p q hp hq w supp e
    (show ¬(e.map Prod.fst).IsDiag from xy.ne) (show ¬(e.map Prod.snd).IsDiag from uv.ne)
  simp_rw [CartesianCoverage.hamiltonian_edge_count _ (ham _) _]
  change (∑ j, if e ∈ (w j).edges then 1 else 0)=_
  rw [h]
  change (if s(x,y) ∈ p.edges ∧ s(u,v) ∈ q.edges then 2 else 0) = _
  split_ifs <;> simp_all


#print axioms pair_snakes
end Rectangular
end GillibertFairTraversal.StrongSnake