import FairIndependentBlowup

namespace GillibertFairTraversal.Lexicographic
open SimpleGraph PathSequences PermutationBundle
variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The second coordinate is the base vertex. Adjacent base layers are fully joined. -/
def graph (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj z w := (z.2=w.2 ∧ G.Adj z.1 w.1) ∨ H.Adj z.2 w.2
  symm.symm := fun _ _ h => h.elim (fun h => Or.inl ⟨h.1.symm,h.2.symm⟩) (fun h => Or.inr h.symm)
  loopless.irrefl := fun _ h => h.elim (fun h => h.2.ne rfl) (fun h => h.ne rfl)

def layer (G : SimpleGraph V) (H : SimpleGraph W) (w : W) : G →g graph G H where
  toFun x := (x,w)
  map_rel' := fun h => Or.inl ⟨rfl,h⟩

variable {a b : W → V} (P : ∀ w,G.Walk (a w) (b w))
set_option backward.isDefEq.respectTransparency false

def follow {u v : W} (q : H.Walk u v) : (graph G H).Walk (a u,u) (b v,v) :=
  match q with
  | .nil => (P u).map (layer G H u)
  | .cons h q' => ((P u).map (layer G H u)).append (.cons (by exact Or.inr h) (follow q'))

private theorem layer_count [DecidableEq W] [DecidableEq V] (u y : W) (x : V) (l : List V) :
    (l.map (fun v => (v,u))).count (x,y) = if u=y then l.count x else 0 := by
  induction l with
  | nil => simp
  | cons z l ih => by_cases hu : u=y <;> by_cases hz : z=x <;> simp_all [Prod.ext_iff]

theorem follow_support [DecidableEq W] [DecidableEq V] {u v : W} (q : H.Walk u v) (x : V) (y : W) :
    (follow P q).support.count (x,y)=(P y).support.count x*q.support.count y := by
  induction q with
  | @nil u =>
    simp only [follow,Walk.support_map,Walk.support_nil]
    change ((P u).support.map (fun v => (v,u))).count _=_
    rw [layer_count]
    by_cases h : u=y
    · subst y; simp
    · simp [h]
  | @cons u w v h q ih =>
    simp only [follow,Walk.support_append,Walk.support_cons,List.tail_cons,List.count_append,
      Walk.support_map,ih,List.count_cons]
    change ((P u).support.map (fun v => (v,u))).count _ + _=_
    rw [layer_count]
    by_cases hu : u=y
    · subst y; simp [Nat.mul_add,Nat.add_comm]
    · simp [hu]

theorem follow_hamiltonian [DecidableEq W] [DecidableEq V] {u v : W} {q : H.Walk u v}
    (hp : ∀ w,(P w).IsHamiltonian) (hq : q.IsHamiltonian) : (follow P q).IsHamiltonian := by
  rintro ⟨x,y⟩
  have h := follow_support P q x y
  rw [hp y x,hq y] at h
  convert h using 1
  simp only [List.count_eq_countP]
  congr 1
  funext z
  simp

/-- Each visited layer contributes the edges of its chosen path. Each dart of the
base walk contributes precisely one edge from its exit vertex to the next entry. -/
theorem follow_edges [DecidableEq W] [DecidableEq V] {u v : W} (q : H.Walk u v) (e : Sym2 (V × W)) :
    (follow P q).edges.count e =
      (q.support.map (fun w => ((P w).map (layer G H w)).edges.count e)).sum +
      q.darts.countP (fun t => decide (s((b t.fst,t.fst),(a t.snd,t.snd))=e)) := by
  induction q with
  | nil => simp [follow]
  | @cons u w v h q ih =>
    simp only [follow,Walk.edges_append,Walk.edges_cons,List.count_append,List.count_cons,
      Walk.support_cons,List.map_cons,List.sum_cons,Walk.darts_cons,List.countP_cons,ih]
    simp only [beq_iff_eq,decide_eq_true_eq, show (layer G H u) (b u)=(b u,u) from rfl]
    omega

#print axioms follow_hamiltonian
#print axioms follow_edges
end GillibertFairTraversal.Lexicographic