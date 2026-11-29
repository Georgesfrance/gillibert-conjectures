import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Tactic

namespace GillibertFairTraversal.CartesianTraversal
open SimpleGraph
set_option backward.isDefEq.respectTransparency false
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Traverses one copy of the first walk per vertex of the second walk. -/
def snake {u v : W} (q : H.Walk u v) {a b : V} (p : G.Walk a b) :
    Σ z : V × W, (G.boxProd H).Walk (a,u) z :=
  match q with
  | .nil => ⟨_,p.boxProdLeft H u⟩
  | .cons h q' =>
    let rest := snake q' p.reverse
    ⟨rest.1,(p.boxProdLeft H u).append (.cons (by exact SimpleGraph.boxProd_adj_right.mpr h) rest.2)⟩

private theorem row_count [DecidableEq V] [DecidableEq W] (l : List V) (x : V) (u y : W) :
    (l.map (fun a => (a,u))).count (x,y) = if u=y then l.count x else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases hu : u=y <;> by_cases ha : a=x <;> simp_all [Prod.ext_iff]

theorem snake_support_count [DecidableEq V] [DecidableEq W]
    {u v : W} (q : H.Walk u v) {a b : V} (p : G.Walk a b) (x : V) (y : W) :
    (snake q p).2.support.count (x,y) = p.support.count x * q.support.count y := by
  induction q generalizing a b with
  | nil =>
    simp only [snake,Walk.boxProdLeft,Walk.support_map,Walk.support_nil]
    change ((p.support.map (fun a => (a,_))).count (x,y)) = _
    rw [row_count]
    split <;> simp_all
  | @cons u w v h q ih =>
    simp only [snake,Walk.support_append,Walk.support_cons,List.tail_cons,List.count_append,
      Walk.boxProdLeft,Walk.support_map]
    change ((p.support.map (fun a => (a,u))).count (x,y)) + _ = _
    rw [row_count,ih p.reverse,Walk.support_reverse,List.count_reverse,List.count_cons]
    by_cases eq : u=y <;> simp_all [Nat.mul_add,Nat.add_comm]

theorem snake_isHamiltonian [DecidableEq V] [DecidableEq W]
    {u v : W} {q : H.Walk u v} {a b : V} {p : G.Walk a b}
    (hp : p.IsHamiltonian) (hq : q.IsHamiltonian) : (snake q p).2.IsHamiltonian := by
  rintro ⟨x,y⟩
  have hh := snake_support_count q p x y
  rw [hp x,hq y] at hh
  convert hh using 1
  simp only [List.count_eq_countP]
  congr 1
  funext z
  simp

/-- Counts transitions between distinct layers of the second factor. -/
def changesLayer [DecidableEq W] (d : (G.boxProd H).Dart) : Bool :=
  decide (d.fst.2 ≠ d.snd.2)

private theorem row_changes [DecidableEq W] {a b : V} (p : G.Walk a b) (y : W) :
    ((p.boxProdLeft H y).darts.countP changesLayer) = 0 := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    simpa [Walk.boxProdLeft, Walk.map_cons, Walk.darts_cons, changesLayer] using ih

theorem snake_layer_changes [DecidableEq W] {u v : W} (q : H.Walk u v)
    {a b : V} (p : G.Walk a b) : (snake q p).2.darts.countP changesLayer = q.length := by
  induction q generalizing a b with
  | nil => exact row_changes p _
  | @cons u w v h q ih =>
    simp only [snake, Walk.darts_append, List.countP_append, row_changes, Nat.zero_add,
      Walk.darts_cons, List.countP_cons, Walk.length_cons]
    simp [changesLayer, h.ne, ← ih p.reverse]

/-- A specific undirected first-factor edge, in one specified layer. -/
def inRow [DecidableEq V] [DecidableEq W] (y : W) (e : Sym2 V)
    (d : (G.boxProd H).Dart) : Bool :=
  decide (d.fst.2 = y ∧ d.snd.2 = y ∧ s(d.fst.1,d.snd.1) = e)

private theorem row_edge [DecidableEq V] [DecidableEq W] {a b : V} (p : G.Walk a b)
    (u y : W) (e : Sym2 V) :
    (p.boxProdLeft H u).darts.countP (inRow y e) = if u=y then p.edges.count e else 0 := by
  induction p with
  | nil => simp [Walk.boxProdLeft]
  | @cons a b c h p ih =>
    change ((_ :: (p.boxProdLeft H u).darts).countP _) = _
    rw [List.countP_cons, ih, Walk.edges_cons, List.count_cons]
    by_cases hy : u=y <;> by_cases he : s(a,b)=e <;> simp_all [inRow]

theorem snake_row_edge_count [DecidableEq V] [DecidableEq W] {u v : W} (q : H.Walk u v)
    {a b : V} (p : G.Walk a b) (y : W) (e : Sym2 V) :
    (snake q p).2.darts.countP (inRow y e) = p.edges.count e * q.support.count y := by
  induction q generalizing a b with
  | nil =>
    simp only [snake, row_edge, Walk.support_nil]
    split <;> simp_all
  | @cons u w v h q ih =>
    simp only [snake, Walk.darts_append, List.countP_append, row_edge, Walk.darts_cons,
      List.countP_cons, ih, Walk.edges_reverse, List.count_reverse, Walk.support_cons, List.count_cons]
    have hne := h.ne
    by_cases hu : u=y <;> by_cases hw : w=y <;> simp_all [inRow, Nat.mul_add, Nat.add_comm]

#print axioms snake_row_edge_count

#print axioms snake_layer_changes

#print axioms snake_support_count
#print axioms snake_isHamiltonian
end GillibertFairTraversal.CartesianTraversal