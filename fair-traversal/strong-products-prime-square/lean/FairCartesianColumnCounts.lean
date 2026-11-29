import FairCartesianTraversal

namespace GillibertFairTraversal.CartesianTraversal
open SimpleGraph
set_option backward.isDefEq.respectTransparency false
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

def inColumn [DecidableEq V] [DecidableEq W] (x : V) (e : Sym2 W)
    (d : (G.boxProd H).Dart) : Bool :=
  decide (d.fst.1=x ∧ d.snd.1=x ∧ s(d.fst.2,d.snd.2)=e)

private theorem no_column_in_row [DecidableEq V] [DecidableEq W]
    {a b : V} (p : G.Walk a b) (u : W) (x : V) (e : Sym2 W) :
    (p.boxProdLeft H u).darts.countP (inColumn x e) = 0 := by
  induction p with
  | nil => rfl
  | @cons a b c h p ih =>
    change ((_ :: (p.boxProdLeft H u).darts).countP _) = _
    rw [List.countP_cons,ih]
    have hn := h.ne
    by_cases ha : a=x <;> by_cases hb : b=x <;> simp_all [inColumn]

theorem snake_column_edge_pair_count [DecidableEq V] [DecidableEq W]
    {u v : W} (q : H.Walk u v) {a b : V} (p : G.Walk a b) (x : V) (e : Sym2 W) :
    (snake q p).2.darts.countP (inColumn x e) +
    (snake q p.reverse).2.darts.countP (inColumn x e) =
      ((if x=a then 1 else 0)+(if x=b then 1 else 0))*q.edges.count e := by
  induction q generalizing a b with
  | nil => simp [snake,no_column_in_row]
  | @cons u w v h q ih =>
    simp only [snake, Walk.darts_append, List.countP_append, no_column_in_row, Nat.zero_add,
      Walk.darts_cons, List.countP_cons, Walk.edges_cons, List.count_cons]
    rw [show p.reverse.reverse = p from p.reverse_reverse]
    have hsum := ih p
    let f := fun z : V => decide (z=x ∧ z=x ∧ s(u,w)=e)
    change (_ + (if f b then 1 else 0)) + (_ + (if f a then 1 else 0)) = _
    have hf (z : V) : (if f z then 1 else 0 : ℕ) =
        (if x=z then 1 else 0) * (if (s(u,w)==e) then 1 else 0) := by
      by_cases hz : z=x
      · subst z
        simp [f]
      · simp [f,hz,Ne.symm hz]
    rw [hf b,hf a,Nat.mul_add,←hsum,Nat.add_mul]
    omega

#print axioms snake_column_edge_pair_count
end GillibertFairTraversal.CartesianTraversal