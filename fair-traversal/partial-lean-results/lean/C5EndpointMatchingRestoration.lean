import C5EndpointCycleAbsorption

namespace GillibertFairTraversal.C5EndpointRestoration
open SimpleGraph TriangleTraceability C5EndpointAbsorption
variable {W V : Type*} [DecidableEq V] {G : SimpleGraph W}
variable {a u f z v w : W}

private theorem count_F (color : W → V) {x y t : W}
    (h : G.Adj x y) (p : G.Walk y t) (he : color x = color y) :
    crossingCount color (Walk.cons h p) = crossingCount color p := by
  simp [crossingCount, Walk.edges_cons, he]

private theorem count_M (color : W → V) {x y t : W}
    (h : G.Adj x y) (p : G.Walk y t) (he : color x ≠ color y) :
    crossingCount color (Walk.cons h p) = crossingCount color p + 1 := by
  simp [crossingCount, Walk.edges_cons, he]

/-- Restore one external edge by rotating to an interior vertex whose
displayed incoming edge is internal. The split is an explicit hypothesis. -/
theorem matching_restoration_inside_path (color : W → V)
    (q : G.Walk a u) (r : G.Walk f z)
    (huf : G.Adj u f) (haf : G.Adj a f)
    (hp : (q.append (Walk.cons huf r)).IsPath)
    (hcut : color u = color f) (hjoin : color a ≠ color f) :
    ∃ s : G.Walk u z, s.IsPath ∧
      (∀ x, x ∈ s.support ↔ x ∈ (q.append (Walk.cons huf r)).support) ∧
      crossingCount color s = crossingCount color (q.append (Walk.cons huf r)) + 1 := by
  classical
  have hperm := rotation_support_perm q r huf haf
  refine ⟨q.reverse.append (Walk.cons haf r), ?_, ?_, ?_⟩
  · exact (Walk.isPath_def _).mpr (hperm.nodup_iff.mpr hp.support_nodup)
  · intro x
    exact hperm.mem_iff
  · simp only [crossingCount_append, crossingCount_reverse,
      count_F color _ _ hcut, count_M color _ _ hjoin]
    omega

/-- If the omitted matching partner lies on another cycle, restore M while
absorbing that cycle too. Both source components are genuine and disjoint. -/
theorem matching_restoration_other_cycle (color : W → V)
    (p : G.Walk a z) (q : G.Walk w v)
    (hvw : G.Adj v w) (hav : G.Adj a v)
    (hp : p.IsPath) (hc : (Walk.cons hvw q).IsCycle)
    (hdisj : ∀ x ∈ p.support, x ∉ q.support)
    (hcut : color v = color w) (hjoin : color a ≠ color v) :
    ∃ s : G.Walk z w, s.IsPath ∧
      (∀ x, x ∈ s.support ↔ x ∈ p.support ∨ x ∈ (Walk.cons hvw q).support) ∧
      crossingCount color s = crossingCount color p +
        crossingCount color (Walk.cons hvw q) + 1 := by
  refine ⟨absorbedPath p q hav, absorbedPath_isPath p q hvw hav hp hc hdisj,
    absorbedPath_support_cycle p q hvw hav, ?_⟩
  classical
  simp only [absorbedPath, crossingCount_append, crossingCount_reverse,
    count_F color _ _ hcut, count_M color _ _ hjoin]
  omega

/-- The first two propagation operations need no hypothesis on the later
omitted matching partner: rotate through F, then absorb the mixed block's
cycle through F. Exactly one external edge has temporarily been removed. -/
theorem rotate_then_absorb (color : W → V)
    (q : G.Walk a u) (r : G.Walk f z) (k : G.Walk w v)
    (huf : G.Adj u f) (haf : G.Adj a f)
    (hvw : G.Adj v w) (huv : G.Adj u v)
    (hp : (q.append (Walk.cons huf r)).IsPath)
    (hc : (Walk.cons hvw k).IsCycle)
    (hdisj : ∀ x ∈ (q.append (Walk.cons huf r)).support, x ∉ k.support)
    (hremoved : color u ≠ color f) (hfirst : color a = color f)
    (hcut : color v = color w) (hsecond : color u = color v) :
    ∃ s : G.Walk z w, s.IsPath ∧
      (∀ x, x ∈ s.support ↔ x ∈ (q.append (Walk.cons huf r)).support ∨
        x ∈ (Walk.cons hvw k).support) ∧
      crossingCount color s + 1 = crossingCount color (q.append (Walk.cons huf r)) +
        crossingCount color (Walk.cons hvw k) := by
  classical
  let p := q.reverse.append (Walk.cons haf r)
  have hperm := rotation_support_perm q r huf haf
  have hpath : p.IsPath :=
    (Walk.isPath_def _).mpr (hperm.nodup_iff.mpr hp.support_nodup)
  have hd : ∀ x ∈ p.support, x ∉ k.support := by
    intro x hx
    exact hdisj x (hperm.mem_iff.mp hx)
  refine ⟨absorbedPath p k huv, absorbedPath_isPath p k hvw huv hpath hc hd, ?_, ?_⟩
  · intro x
    rw [absorbedPath_support_cycle p k hvw huv]
    exact or_congr hperm.mem_iff Iff.rfl
  · rw [absorbedPath_crossingCount color p k hvw huv hcut hsecond]
    have hcount := rotation_crossingCount_decreases color q r huf haf hremoved hfirst
    change crossingCount color p + 1 = _ at hcount
    omega

#print axioms matching_restoration_inside_path
#print axioms matching_restoration_other_cycle
#print axioms rotate_then_absorb
end GillibertFairTraversal.C5EndpointRestoration
