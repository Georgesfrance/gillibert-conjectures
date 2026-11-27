import TriangleTraceabilityRotation

namespace GillibertFairTraversal.C5EndpointAbsorption
open SimpleGraph TriangleTraceability
variable {W V : Type*} [DecidableEq V] {G : SimpleGraph W}

variable {a z v w : W}

/-- Remove the displayed first edge of a genuine cycle and join its final
vertex to the initial endpoint of the old path. -/
def absorbedPath (p : G.Walk a z) (q : G.Walk w v)
    (hav : G.Adj a v) : G.Walk z w :=
  p.reverse.append (Walk.cons hav q.reverse)

theorem absorbedPath_isPath (p : G.Walk a z) (q : G.Walk w v)
    (hvw : G.Adj v w) (hav : G.Adj a v)
    (hp : p.IsPath) (hc : (Walk.cons hvw q).IsCycle)
    (hdisj : ∀ x ∈ p.support, x ∉ q.support) :
    (absorbedPath p q hav).IsPath := by
  have hq : q.IsPath := by simpa using hc.isPath_tail
  rw [Walk.isPath_def]
  simp only [absorbedPath, Walk.support_append, Walk.support_cons,
    List.tail_cons, Walk.support_reverse]
  rw [List.nodup_append]
  refine ⟨by simpa using hp.support_nodup, by simpa using hq.support_nodup, ?_⟩
  intro x hx y hy heq
  subst y
  exact hdisj x (List.mem_reverse.mp hx) (List.mem_reverse.mp hy)

theorem absorbedPath_support (p : G.Walk a z) (q : G.Walk w v)
    (hav : G.Adj a v) (x : W) :
    x ∈ (absorbedPath p q hav).support ↔ x ∈ p.support ∨ x ∈ q.support := by
  simp [absorbedPath, Walk.support_append, Walk.support_cons]

theorem absorbedPath_support_cycle (p : G.Walk a z) (q : G.Walk w v)
    (hvw : G.Adj v w) (hav : G.Adj a v) (x : W) :
    x ∈ (absorbedPath p q hav).support ↔
      x ∈ p.support ∨ x ∈ (Walk.cons hvw q).support := by
  rw [absorbedPath_support]
  simp only [Walk.support_cons, List.mem_cons]
  have hv : v ∈ q.support := q.end_mem_support
  aesop

theorem absorbedPath_length (p : G.Walk a z) (q : G.Walk w v)
    (hvw : G.Adj v w) (hav : G.Adj a v) :
    (absorbedPath p q hav).length = p.length + (Walk.cons hvw q).length := by
  simp [absorbedPath]

theorem absorbedPath_crossingCount (f : W → V)
    (p : G.Walk a z) (q : G.Walk w v)
    (hvw : G.Adj v w) (hav : G.Adj a v)
    (hcut : f v = f w) (hjoin : f a = f v) :
    crossingCount f (absorbedPath p q hav) =
      crossingCount f p + crossingCount f (Walk.cons hvw q) := by
  simp [absorbedPath, crossingCount, Walk.edges_cons, hcut, hjoin]

/-- Absorb an actual disjoint cycle into an actual path. Both exchanged
edges remain inside blocks, so the external-edge count is unchanged. -/
theorem endpoint_cycle_absorption (f : W → V)
    (p : G.Walk a z) (q : G.Walk w v)
    (hvw : G.Adj v w) (hav : G.Adj a v)
    (hp : p.IsPath) (hc : (Walk.cons hvw q).IsCycle)
    (hdisj : ∀ x ∈ p.support, x ∉ q.support)
    (hcut : f v = f w) (hjoin : f a = f v) :
    ∃ r : G.Walk z w, r.IsPath ∧
      (∀ x, x ∈ r.support ↔ x ∈ p.support ∨ x ∈ (Walk.cons hvw q).support) ∧
      crossingCount f r = crossingCount f p + crossingCount f (Walk.cons hvw q) := by
  exact ⟨absorbedPath p q hav,
    absorbedPath_isPath p q hvw hav hp hc hdisj,
    absorbedPath_support_cycle p q hvw hav,
    absorbedPath_crossingCount f p q hvw hav hcut hjoin⟩

#print axioms endpoint_cycle_absorption

end GillibertFairTraversal.C5EndpointAbsorption
