import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.Tauto

namespace GillibertFairTraversal.C5AdjacentMixedStandalone
open SimpleGraph
variable {W V : Type*} [DecidableEq V] {G : SimpleGraph W}

/-- Definitionally identical to the frozen crossingCount, without importing
its global Mathlib environment. No bridge import is needed for this proof. -/
def crossingCount (color : W → V) {a b : W} (p : G.Walk a b) : ℕ :=
  (p.edges.filter fun e => ¬ (e.map color).IsDiag).length

theorem crossingCount_append (color : W → V) {a b c : W}
    (p : G.Walk a b) (q : G.Walk b c) :
    crossingCount color (p.append q) = crossingCount color p + crossingCount color q := by
  simp [crossingCount, Walk.edges_append, List.filter_append]

theorem crossingCount_reverse (color : W → V) {a b : W} (p : G.Walk a b) :
    crossingCount color p.reverse = crossingCount color p := by
  simp [crossingCount, Walk.edges_reverse, List.filter_reverse]

variable {b d h x y z : W}

/-- Middle block cyclic order d,b,x,y,h. Its old 3-run b-d-h is
the initial path segment and its old 2-run x-y lies on a disjoint cycle. -/
def adjacentAbsorbedPath (R : G.Walk h z) (q : G.Walk y x)
    (hbd : G.Adj b d) (hbx : G.Adj b x) (hyh : G.Adj y h) : G.Walk d z :=
  Walk.cons hbd.symm (Walk.cons hbx (q.reverse.append (Walk.cons hyh R)))

theorem adjacentAbsorbedPath_isPath
    (R : G.Walk h z) (q : G.Walk y x)
    (hbd : G.Adj b d) (hdh : G.Adj d h) (hxy : G.Adj x y)
    (hbx : G.Adj b x) (hyh : G.Adj y h)
    (hp : (Walk.cons hbd (Walk.cons hdh R)).IsPath)
    (hc : (Walk.cons hxy q).IsCycle)
    (hdisj : ∀ v ∈ (Walk.cons hbd (Walk.cons hdh R)).support, v ∉ q.support) :
    (adjacentAbsorbedPath R q hbd hbx hyh).IsPath := by
  have hq : q.IsPath := by simpa using hc.isPath_tail
  have hn : (b :: d :: R.support).Nodup := hp.support_nodup
  obtain ⟨hb,hn'⟩ := List.nodup_cons.mp hn
  obtain ⟨hd,hr⟩ := List.nodup_cons.mp hn'
  have hbq : b ∉ q.support := hdisj b (by simp)
  have hdq : d ∉ q.support := hdisj d (by simp)
  have hrq : ∀ u ∈ R.support, u ∉ q.support := by
    intro u hu
    exact hdisj u (by simp [hu])
  rw [Walk.isPath_def]
  simp only [adjacentAbsorbedPath, Walk.support_cons, Walk.support_append,
    List.tail_cons, Walk.support_reverse]
  apply List.nodup_cons.mpr
  constructor
  · intro hm
    simp only [List.mem_cons, List.mem_append, List.mem_reverse] at hm
    rcases hm with he | he | he
    · exact hb (by simp [he])
    · exact hdq he
    · exact hd he
  · apply List.nodup_cons.mpr
    constructor
    · intro hm
      rcases List.mem_append.mp hm with hm | hm
      · exact hbq (List.mem_reverse.mp hm)
      · exact hb (by simp [hm])
    · apply List.nodup_append.mpr
      refine ⟨by simpa using hq.support_nodup,hr,?_⟩
      intro u hu v hv he
      subst v
      exact hrq u hv (List.mem_reverse.mp hu)

theorem adjacentAbsorbedPath_support
    (R : G.Walk h z) (q : G.Walk y x)
    (hbd : G.Adj b d) (hdh : G.Adj d h) (hxy : G.Adj x y)
    (hbx : G.Adj b x) (hyh : G.Adj y h) (v : W) :
    v ∈ (adjacentAbsorbedPath R q hbd hbx hyh).support ↔
      v ∈ (Walk.cons hbd (Walk.cons hdh R)).support ∨
      v ∈ (Walk.cons hxy q).support := by
  have hx : x ∈ q.support := q.end_mem_support
  simp only [adjacentAbsorbedPath, Walk.support_cons, Walk.support_append,
    List.tail_cons, Walk.support_reverse, List.mem_cons, List.mem_append,
    List.mem_reverse]
  have hxx : v = x → v ∈ q.support := by
    intro he
    subst v
    exact hx
  tauto

private theorem count_F (color : W → V) {u v t : W}
    (h : G.Adj u v) (p : G.Walk v t) (he : color u = color v) :
    crossingCount color (Walk.cons h p) = crossingCount color p := by
  simp [crossingCount, Walk.edges_cons, he]

/-- Actual cycle absorption for the adjacent-middle-port case, including
the global order forced by the initial 3-run. Matching count is unchanged. -/
theorem adjacent_mixed_absorption (color : W → V)
    (R : G.Walk h z) (q : G.Walk y x)
    (hbd : G.Adj b d) (hdh : G.Adj d h) (hxy : G.Adj x y)
    (hbx : G.Adj b x) (hyh : G.Adj y h)
    (hp : (Walk.cons hbd (Walk.cons hdh R)).IsPath)
    (hc : (Walk.cons hxy q).IsCycle)
    (hdisj : ∀ v ∈ (Walk.cons hbd (Walk.cons hdh R)).support, v ∉ q.support)
    (hbdF : color b = color d) (hdhF : color d = color h)
    (hxyF : color x = color y) (hbxF : color b = color x)
    (hyhF : color y = color h) :
    ∃ p : G.Walk d z, p.IsPath ∧
      (∀ v, v ∈ p.support ↔ v ∈ (Walk.cons hbd (Walk.cons hdh R)).support ∨
        v ∈ (Walk.cons hxy q).support) ∧
      crossingCount color p = crossingCount color (Walk.cons hbd (Walk.cons hdh R)) +
        crossingCount color (Walk.cons hxy q) := by
  refine ⟨adjacentAbsorbedPath R q hbd hbx hyh,
    adjacentAbsorbedPath_isPath R q hbd hdh hxy hbx hyh hp hc hdisj,
    adjacentAbsorbedPath_support R q hbd hdh hxy hbx hyh, ?_⟩
  classical
  simp only [adjacentAbsorbedPath, crossingCount_append, crossingCount_reverse,
    count_F color _ _ hbdF.symm, count_F color _ _ hbdF,
    count_F color _ _ hdhF, count_F color _ _ hxyF,
    count_F color _ _ hbxF, count_F color _ _ hyhF]
  exact Nat.add_comm _ _

#print axioms adjacent_mixed_absorption
end GillibertFairTraversal.C5AdjacentMixedStandalone
