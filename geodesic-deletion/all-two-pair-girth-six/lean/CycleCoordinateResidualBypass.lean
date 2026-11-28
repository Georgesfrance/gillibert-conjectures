import SpecifiedEvenResidualBypass
import CycleFirstEdgeResidual

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- A real even minimum cycle with specified first two vertices and
penultimate vertex supplies the specified residual bypass. -/
theorem cycle_coordinates_supply_specified_residual_bypass
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v w y z : V}
    (hdeg : G.degree v=3) (r : ℕ) (hr : 2≤r) (hg : G.girth=2*r)
    (hnotfull : ¬ (∀ a b, G.Adj v a → G.Adj v b → a≠b → MinimumCyclePair G v a b))
    (hua : G.Adj u v) (q : G.Walk v w) (hp : (q.cons hua).length=G.dist u w)
    (hza : z≠q.getVert 1)
    (c : G.Walk u u) (hc : c.IsCycle) (hcl : c.length=2*r)
    (hc1 : c.getVert 1=v) (hc2 : c.getVert 2=z) (hcpen : c.penultimate=y) :
    ∃ hy : y∉(q.cons hua).support, ∃ hz : z∉(q.cons hua).support,
      (G.induce {s | s∉(q.cons hua).support}).Reachable ⟨y,hy⟩ ⟨z,hz⟩ := by
  classical
  obtain ⟨a,b,hub,hub',T,hab,hEq⟩ := even_cycle_two_arc_decomposition c hc
  have ha : a=v := by
    have he : c.getVert 1=a := by rw [hEq]; simp [Walk.concat_eq_append]
    exact he.symm.trans hc1
  have hb : b=y := by
    have he : c.penultimate=b := by rw [hEq]; exact Walk.penultimate_concat (T.cons hub) hub'.symm
    exact he.symm.trans hcpen
  cases T with
  | nil => have hh := congrArg Walk.length hEq; simp only [Walk.length_concat,Walk.length_cons,Walk.length_nil] at hh; omega
  | @cons a z' b haz R =>
    subst a
    subst b
    have hzcoord : z'=z := by
      have he : c.getVert 2=z' := by rw [hEq]; simp [Walk.concat_eq_append]
      exact he.symm.trans hc2
    subst z'
    have hCycle : (((R.cons haz).cons hub).concat hub'.symm).IsCycle := hEq ▸ hc
    obtain ⟨hRev,hRevlen⟩ := cycle_first_edge_reversed_residual hub haz hub' R hCycle
    have hlen : (((R.reverse.cons hub').cons hub.symm).concat haz.symm).length=2*r := by
      rw [hRevlen,← hEq,hcl]
    exact specified_minimum_even_cycle_residual_bypass G hdeg r hr hg hnotfull hua q hp
      hub' R.reverse haz hza hRev hlen

theorem far_endpoint_cycle_coordinates_supply_specified_residual_bypass
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v w y z : V}
    (hdeg : G.degree v=3) (r : ℕ) (hr : 2≤r) (hg : G.girth=2*r)
    (hnotfull : ¬ (∀ a b, G.Adj v a → G.Adj v b → a≠b → MinimumCyclePair G v a b))
    (hua : G.Adj u v) (q : G.Walk v w) (hp : (q.cons hua).length=G.dist u w)
    (hza : z≠q.getVert 1)
    (c : G.Walk v v) (hc : c.IsCycle) (hcl : c.length=2*r)
    (hc1 : c.getVert 1=u) (hc2 : c.getVert 2=y) (hcpen : c.penultimate=z) :
    ∃ hy : y∉(q.cons hua).support, ∃ hz : z∉(q.cons hua).support,
      (G.induce {s | s∉(q.cons hua).support}).Reachable ⟨y,hy⟩ ⟨z,hz⟩ := by
  classical
  obtain ⟨a,b,hva,hvb,T,hab,hEq⟩ := even_cycle_two_arc_decomposition c hc
  have ha : a=u := by
    have he : c.getVert 1=a := by rw [hEq]; simp [Walk.concat_eq_append]
    exact he.symm.trans hc1
  have hb : b=z := by
    have he : c.penultimate=b := by rw [hEq]; exact Walk.penultimate_concat (T.cons hva) hvb.symm
    exact he.symm.trans hcpen
  cases T with
  | nil => have hh := congrArg Walk.length hEq; simp only [Walk.length_concat,Walk.length_cons,Walk.length_nil] at hh; omega
  | @cons a y' b hay R =>
    subst a
    subst b
    have hycoord : y'=y := by
      have he : c.getVert 2=y' := by rw [hEq]; simp [Walk.concat_eq_append]
      exact he.symm.trans hc2
    subst y'
    have hCycle : (((R.cons hay).cons hva).concat hvb.symm).IsCycle := hEq ▸ hc
    have hlen : (((R.cons hay).cons hva).concat hvb.symm).length=2*r := by rw [← hEq,hcl]
    exact specified_minimum_even_cycle_residual_bypass G hdeg r hr hg hnotfull hua q hp
      hay R hvb hza hCycle hlen

#print axioms cycle_coordinates_supply_specified_residual_bypass
#print axioms far_endpoint_cycle_coordinates_supply_specified_residual_bypass
end GillibertGeodesicDeletion
