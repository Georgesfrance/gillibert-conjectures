import FairStrongPathSnake
import FairStrongProduct

namespace GillibertFairTraversal.StrongSnake
open SimpleGraph

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {a b : V} {c d : W}

/-- Ranks along a Hamiltonian walk give a spanning copy of the path graph. -/
def pathHom (p : G.Walk a b) : pathGraph (p.length+1) →g G where
  toFun i := p.getVert i.val
  map_rel' := by
    intro i j h
    change G.Adj (p.getVert i.val) (p.getVert j.val)
    rcases pathGraph_adj.mp h with h|h
    · rw [←h]
      exact p.adj_getVert_succ (by have := j.isLt; omega)
    · rw [←h]
      exact (p.adj_getVert_succ (by have := i.isLt; omega)).symm

theorem pathHom_bijective [DecidableEq V] (p : G.Walk a b) (hp : p.IsHamiltonian) :
    Function.Bijective (pathHom p) := by
  constructor
  · intro i j h
    exact Fin.ext (hp.isPath.getVert_injOn (Nat.le_of_lt_succ i.isLt)
      (Nat.le_of_lt_succ j.isLt) h)
  · intro v
    obtain ⟨i,hi,hil⟩ := Walk.mem_support_iff_exists_getVert.mp (hp.mem_support v)
    exact ⟨⟨i,by omega⟩,hi⟩

def strongHom {V' W' : Type} {G' : SimpleGraph V'} {H' : SimpleGraph W'}
    (f : G →g G') (g : H →g H') : strongProd G H →g strongProd G' H' where
  toFun z := (f z.1,g z.2)
  map_rel' := by
    rintro x y (⟨h,e⟩|⟨e,h⟩|⟨h,k⟩)
    · exact Or.inl ⟨f.map_rel h,congrArg g e⟩
    · exact Or.inr (Or.inl ⟨congrArg f e,g.map_rel h⟩)
    · exact Or.inr (Or.inr ⟨f.map_rel h,g.map_rel k⟩)

/-- All four rank-grid snakes are Hamiltonian paths in the actual factor product.
The support formula fixes their order, permitting subsequent incidence counts. -/
theorem factor_snake_hamiltonian [DecidableEq V] [DecidableEq W]
    (p : G.Walk a b) (q : H.Walk c d) (hp : p.IsHamiltonian) (hq : q.IsHamiltonian)
    (phase : Fin 2) (rev : Bool) :
    ∃ u v, ∃ w : (strongProd G H).Walk u v, w.IsHamiltonian ∧
      w.support = (List.ofFn (snakeOrder (p.length+1) (q.length+1) phase rev)).map
        (fun z => (p.getVert z.1.val,q.getVert z.2.val)) := by
  let K := strongProd (pathGraph (p.length+1)) (pathGraph (q.length+1))
  obtain ⟨x,y,s,hs,hlist⟩ := snake_hamiltonian K (fun h => Or.inl ⟨h,rfl⟩)
    (fun h => Or.inr (Or.inl ⟨rfl,h⟩)) (fun h k => Or.inr (Or.inr ⟨h,k⟩))
    (Nat.succ_pos _) (Nat.succ_pos _) phase rev
  let f := strongHom (pathHom p) (pathHom q)
  have hf : Function.Bijective f := (pathHom_bijective p hp).prodMap (pathHom_bijective q hq)
  exact ⟨f x,f y,s.map f,hs.map f hf,by rw [Walk.support_map,hlist]; rfl⟩

#print axioms factor_snake_hamiltonian
end GillibertFairTraversal.StrongSnake