import FairStrongSnakeTransport
import FairStrongDiagonalSteps

namespace GillibertFairTraversal.StrongSnake
open SimpleGraph

/-- On the original factor vertices, both diagonals above consecutive factor
edges occur in exactly the phase prescribed by the lower second rank. -/
theorem factor_snake_diagonals {V W : Type} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {a b : V} {c d : W}
    (p : G.Walk a b) (q : H.Walk c d) (hp : p.IsHamiltonian) (hq : q.IsHamiltonian)
    (phase : Fin 2) (rev : Bool) :
    ∃ u v, ∃ w : (strongProd G H).Walk u v, w.IsHamiltonian ∧
      w.support = (List.ofFn (snakeOrder (p.length+1) (q.length+1) phase rev)).map
        (fun z => (p.getVert z.1.val,q.getVert z.2.val)) ∧
      ∀ (x z : Fin (p.length+1)) (y t : Fin (q.length+1)), AdjacentRank x z → y.val+1=t.val →
      (s((p.getVert x.val,q.getVert y.val),(p.getVert z.val,q.getVert t.val)) ∈ w.edges
        ↔ y.val%2=phase.val) ∧
      (s((p.getVert x.val,q.getVert t.val),(p.getVert z.val,q.getVert y.val)) ∈ w.edges
        ↔ y.val%2=phase.val) := by
  let K := strongProd (pathGraph (p.length+1)) (pathGraph (q.length+1))
  obtain ⟨a,b,s,hs,hlist⟩ := snake_hamiltonian K (fun h => Or.inl ⟨h,rfl⟩)
    (fun h => Or.inr (Or.inl ⟨rfl,h⟩)) (fun h k => Or.inr (Or.inr ⟨h,k⟩))
    (Nat.succ_pos _) (Nat.succ_pos _) phase rev
  let f := strongHom (pathHom p) (pathHom q)
  have hf : Function.Bijective f := (pathHom_bijective p hp).prodMap (pathHom_bijective q hq)
  refine ⟨f a,f b,s.map f,hs.map f hf,by rw [Walk.support_map,hlist]; rfl,?_⟩
  have liftEdge (i j) : s(f i,f j) ∈ (s.map f).edges ↔ s(i,j) ∈ s.edges := by
    rw [Walk.edges_map,List.mem_map]
    constructor
    · rintro ⟨e,he,eq⟩
      have h : e = s(i,j) := Sym2.map.injective hf.injective eq
      rwa [←h]
    · intro h
      exact ⟨_,h,rfl⟩
  intro x z y t hx hy
  change (s(f (x,y),f (z,t)) ∈ _ ↔ _) ∧ (s(f (x,t),f (z,y)) ∈ _ ↔ _)
  rw [liftEdge,liftEdge]
  exact diagonal_walk_edges_iff s phase rev hlist hx hy

#print axioms factor_snake_diagonals
end GillibertFairTraversal.StrongSnake