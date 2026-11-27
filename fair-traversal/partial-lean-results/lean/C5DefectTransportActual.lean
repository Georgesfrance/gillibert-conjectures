import C5DefectTransport

namespace GillibertFairTraversal.C5DefectTransportActual
open SimpleGraph TriangleTraceability C5DefectTransport
variable {W V : Type*} [DecidableEq V] {G : SimpleGraph W}
variable {a b c z d e f g : W}

private theorem count_F (color : W → V) {x y t : W}
    (h : G.Adj x y) (p : G.Walk y t) (he : color x = color y) :
    crossingCount color (Walk.cons h p) = crossingCount color p := by
  simp [crossingCount, Walk.edges_cons, he]

private theorem count_M (color : W → V) {x y t : W}
    (h : G.Adj x y) (p : G.Walk y t) (he : color x ≠ color y) :
    crossingCount color (Walk.cons h p) = crossingCount color p + 1 := by
  simp [crossingCount, Walk.edges_cons, he]

/-- Actual C5 middle-block switch: the new matching edge is the LAST bridge.
The first two new bridges stay inside the defect and middle blocks. -/
theorem defect_transport_actual (color : W → V)
    (A : G.Walk a b) (B : G.Walk c z) (C : G.Walk d e) (D : G.Walk f g)
    (hbc : G.Adj b c) (hef : G.Adj e f) (hgd : G.Adj g d)
    (hca : G.Adj c a) (hbg : G.Adj b g) (hfd : G.Adj f d)
    (hp : (sourcePath A B hbc).IsPath)
    (hc : (Walk.cons hgd (openedCycle C D hef)).IsCycle)
    (hdisj : ∀ x ∈ (sourcePath A B hbc).support,
      x ∉ (openedCycle C D hef).support)
    (hbcM : color b ≠ color c) (hfdM : color f ≠ color d)
    (hefF : color e = color f) (hgdF : color g = color d)
    (hcaF : color c = color a) (hbgF : color b = color g) :
    ∃ r : G.Walk z e, r.IsPath ∧
      (∀ x, x ∈ r.support ↔ x ∈ (sourcePath A B hbc).support ∨
        x ∈ (Walk.cons hgd (openedCycle C D hef)).support) ∧
      crossingCount color r = crossingCount color (sourcePath A B hbc) +
        crossingCount color (Walk.cons hgd (openedCycle C D hef)) := by
  refine ⟨transportedPath A B C D hca hbg hfd,
    transportedPath_isPath A B C D hbc hef hgd hca hbg hfd hp hc hdisj,
    transportedPath_support A B C D hbc hef hgd hca hbg hfd, ?_⟩
  classical
  simp only [transportedPath, sourcePath, openedCycle, crossingCount_append,
    crossingCount_reverse, count_F color _ _ hefF,
    count_F color _ _ hgdF, count_F color _ _ hcaF,
    count_F color _ _ hbgF, count_M color _ _ hbcM,
    count_M color _ _ hfdM]
  omega

#print axioms defect_transport_actual
end GillibertFairTraversal.C5DefectTransportActual
