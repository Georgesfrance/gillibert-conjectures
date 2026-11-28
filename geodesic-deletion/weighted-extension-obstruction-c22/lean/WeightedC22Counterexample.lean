import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.Basic
import Lean.Elab.Tactic.Omega

namespace GillibertWeightedCounterexample
open SimpleGraph

/- A finite auxiliary counterexample to WEIGHTED geodesic deletion.
It is not a counterexample to ordinary GD or Fair. All finite checks
use kernel decide, never native_decide. -/
def graph : SimpleGraph (Fin 22) where
  Adj u v := v=u+1 ∨ u=v+1 ∨ v=u+3 ∨ u=v+3
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel graph.Adj := fun u v =>
  inferInstanceAs (Decidable (v=u+1 ∨ u=v+1 ∨ v=u+3 ∨ u=v+3))

def edgeCost (u v : Fin 22) : ℕ := if v=u+1 ∨ u=v+1 then 1 else 3

def potential (u : Fin 22) : ℕ := min u.val (22-u.val)

def walkCost : {u v : Fin 22} → graph.Walk u v → ℕ
  | _,_,.nil => 0
  | _,_,@Walk.cons _ _ u v _ _ p => edgeCost u v + walkCost p

theorem potential_edge_bound : ∀ u v : Fin 22,
    graph.Adj u v → potential v ≤ potential u + edgeCost u v := by decide

theorem potential_walk_bound {u v : Fin 22} (p : graph.Walk u v) :
    potential v ≤ potential u + walkCost p := by
  induction p with
  | nil => simp [walkCost]
  | @cons u v w h p ih =>
    have hh := potential_edge_bound u v h
    change potential w ≤ potential u + (edgeCost u v + walkCost p)
    omega

def path : graph.Walk 0 7 :=
  Walk.cons (by decide : graph.Adj 0 1)
    (Walk.cons (by decide : graph.Adj 1 2)
      (Walk.cons (by decide : graph.Adj 2 5)
        (Walk.cons (by decide : graph.Adj 5 6)
          (Walk.cons (by decide : graph.Adj 6 7) Walk.nil))))

theorem path_isPath : path.IsPath := by simp [Walk.isPath_def,path]

theorem path_cost : walkCost path=7 := by decide

theorem path_is_weighted_shortest (q : graph.Walk 0 7) :
    walkCost path ≤ walkCost q := by
  rw [path_cost]
  have hh := potential_walk_bound q
  change 7 ≤ 0+walkCost q at hh
  simpa using hh

def isolatedSide (u : Fin 22) : Prop := u=3 ∨ u=4

instance (u : Fin 22) : Decidable (isolatedSide u) :=
  inferInstanceAs (Decidable (u=3 ∨ u=4))

theorem surviving_edge_closed : ∀ u v : Fin 22,
    u ∉ path.support → v ∉ path.support → graph.Adj u v →
      isolatedSide u → isolatedSide v := by decide

theorem path_complement_not_connected :
    ¬(graph.induce {u | u ∉ path.support}).Connected := by
  let S : Set (Fin 22) := {u | u ∉ path.support}
  let x : S := ⟨3,by decide⟩
  let y : S := ⟨8,by decide⟩
  have hprop : ∀ {a b : S}, (graph.induce S).Walk a b →
      isolatedSide a.val → isolatedSide b.val := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons a b c h p ih =>
      intro ha
      exact ih (surviving_edge_closed a.val b.val a.property b.property h ha)
  intro hc
  obtain ⟨q⟩ := hc.preconnected x y
  have hy := hprop q (by decide : isolatedSide x.val)
  exact (by decide : ¬isolatedSide y.val) hy

theorem rotation_inverse : ∀ k x : Fin 22,
    (x+k)-k=x ∧ (x-k)+k=x := by decide

theorem rotation_preserves_adjacency : ∀ k u v : Fin 22,
    graph.Adj (u+k) (v+k) ↔ graph.Adj u v := by decide

def rotation (k : Fin 22) : graph ≃g graph where
  toFun x := x+k
  invFun x := x-k
  left_inv x := (rotation_inverse k x).1
  right_inv x := (rotation_inverse k x).2
  map_rel_iff' := fun {u v} => rotation_preserves_adjacency k u v

theorem actual_vertex_transitive : ∀ u v : Fin 22,
    ∃ φ : graph ≃g graph, φ u=v := by
  have h : ∀ u v : Fin 22, u+(v-u)=v := by decide
  intro u v
  exact ⟨rotation (v-u),h u v⟩

theorem rotation_preserves_cost : ∀ k u v : Fin 22,
    edgeCost (u+k) (v+k)=edgeCost u v := by decide

theorem graph_connected : graph.Connected := by
  have hstep : ∀ u : Fin 22, graph.Adj u (u+1) := by decide
  have hr : ∀ (n : ℕ) (hn : n < 22), graph.Reachable 0 ⟨n,hn⟩ := by
    intro n
    induction n with
    | zero => intro hn; exact .rfl
    | succ n ih =>
      intro hn
      have hh := ih (by omega)
      have he : graph.Adj (⟨n,by omega⟩ : Fin 22) ⟨n+1,by omega⟩ := by
        have heq : (⟨n+1,by omega⟩ : Fin 22)=(⟨n,by omega⟩ : Fin 22)+1 := by
          apply Fin.ext
          change n+1=(n+1)%22
          omega
        rw [heq]
        exact hstep _
      exact hh.trans he.reachable
  refine ⟨?_⟩
  intro u v
  exact (hr u.val u.isLt).symm.trans (hr v.val v.isLt)

theorem edge_cost_positive : ∀ u v : Fin 22, 0 < edgeCost u v := by decide

theorem edge_cost_symmetric : ∀ u v : Fin 22, edgeCost u v=edgeCost v u := by decide

theorem connected_vertex_transitive_positive_weighted_geodesic_deletion_counterexample :
    graph.Connected ∧
    (∀ u v : Fin 22, ∃ φ : graph ≃g graph, φ u=v) ∧
    (∀ u v : Fin 22, 0 < edgeCost u v) ∧
    (∀ u v : Fin 22, edgeCost u v=edgeCost v u) ∧
    (∀ k u v : Fin 22, edgeCost (u+k) (v+k)=edgeCost u v) ∧
    path.IsPath ∧ walkCost path=7 ∧
    (∀ q : graph.Walk 0 7, walkCost path ≤ walkCost q) ∧
    ¬(graph.induce {u | u ∉ path.support}).Connected :=
  ⟨graph_connected,actual_vertex_transitive,edge_cost_positive,edge_cost_symmetric,
    rotation_preserves_cost,path_isPath,path_cost,path_is_weighted_shortest,
    path_complement_not_connected⟩

#print axioms potential_walk_bound
#print axioms path_is_weighted_shortest
#print axioms path_complement_not_connected
#print axioms actual_vertex_transitive
#print axioms rotation_preserves_cost
#print axioms graph_connected
#print axioms connected_vertex_transitive_positive_weighted_geodesic_deletion_counterexample
end GillibertWeightedCounterexample
