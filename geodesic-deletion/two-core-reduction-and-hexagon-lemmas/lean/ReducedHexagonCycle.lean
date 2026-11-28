import EvenPairTransport

namespace GillibertGeodesicDeletion
open SimpleGraph

private theorem triangle_impossible_of_girth_ge_four
    {V : Type*} (G : SimpleGraph V) (hg : 4 ≤ G.girth)
    {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x) : False := by
  have hp : (hyz.toWalk.cons hxy).IsPath := by
    rw [Walk.cons_isPath_iff]
    exact ⟨hyz.isPath_toWalk, by simp [hxy.ne,hzx.ne.symm]⟩
  have he := paths_eq_of_sum_length_lt_girth hp hzx.symm.isPath_toWalk
    (by simp only [Walk.length_cons,Walk.length_nil]; omega)
  have hh := congrArg Walk.length he
  simp at hh

/-- A cyclically nonbacktracking closed walk of length six is a genuine
cycle when the ambient graph has no triangles. No transitivity is assumed. -/
theorem reduced_hexagon_isCycle_of_girth_ge_four
    {V : Type*} (G : SimpleGraph V) (hg : 4 ≤ G.girth)
    {a b c d e f : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hde : G.Adj d e) (hef : G.Adj e f) (hfa : G.Adj f a)
    (hac : a ≠ c) (hbd : b ≠ d) (hce : c ≠ e)
    (hdf : d ≠ f) (hea : e ≠ a) (hfb : f ≠ b) :
    (Walk.cons hab (Walk.cons hbc (Walk.cons hcd (Walk.cons hde
      (Walk.cons hef (Walk.cons hfa Walk.nil)))))).IsCycle := by
  have had : a ≠ d := by
    intro h
    exact triangle_impossible_of_girth_ge_four G hg hab hbc (h ▸ hcd)
  have hbe : b ≠ e := by
    intro h
    exact triangle_impossible_of_girth_ge_four G hg hbc hcd (h ▸ hde)
  have hcf : c ≠ f := by
    intro h
    exact triangle_impossible_of_girth_ge_four G hg hcd hde (h ▸ hef)
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  constructor
  · simp [Walk.isPath_def, Walk.support_cons, Walk.support_nil,
      hab.ne, hbc.ne, hcd.ne, hde.ne, hef.ne, hfa.ne,
      hac, hbd, hce, hdf, hea, hfb.symm, had, hbe, hcf, ne_comm]
  · simp

#print axioms reduced_hexagon_isCycle_of_girth_ge_four
end GillibertGeodesicDeletion
