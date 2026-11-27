import C5EndpointCycleAbsorption

namespace GillibertFairTraversal.C5DefectTransport
open SimpleGraph TriangleTraceability
variable {W V : Type*} [DecidableEq V] {G : SimpleGraph W}
variable {a b c z d e f g : W}

private theorem count_cons_F (color : W → V) {x y t : W}
    (hxy : G.Adj x y) (p : G.Walk y t) (heq : color x = color y) :
    crossingCount color (Walk.cons hxy p) = crossingCount color p := by
  simp [crossingCount, Walk.edges_cons, heq]

private theorem count_cons_M (color : W → V) {x y t : W}
    (hxy : G.Adj x y) (p : G.Walk y t) (hne : color x ≠ color y) :
    crossingCount color (Walk.cons hxy p) = crossingCount color p + 1 := by
  simp [crossingCount, Walk.edges_cons, hne]

def sourcePath (A : G.Walk a b) (B : G.Walk c z)
    (hbc : G.Adj b c) : G.Walk a z := A.append (Walk.cons hbc B)

def openedCycle (C : G.Walk d e) (D : G.Walk f g)
    (hef : G.Adj e f) : G.Walk d g := C.append (Walk.cons hef D)

def transportedPath (A : G.Walk a b) (B : G.Walk c z)
    (C : G.Walk d e) (D : G.Walk f g)
    (hca : G.Adj c a) (hbg : G.Adj b g) (hfd : G.Adj f d) : G.Walk z e :=
  B.reverse.append (Walk.cons hca
    (A.append (Walk.cons hbg (D.reverse.append (Walk.cons hfd C)))))

theorem transportedPath_isPath
    (A : G.Walk a b) (B : G.Walk c z) (C : G.Walk d e) (D : G.Walk f g)
    (hbc : G.Adj b c) (hef : G.Adj e f) (hgd : G.Adj g d)
    (hca : G.Adj c a) (hbg : G.Adj b g) (hfd : G.Adj f d)
    (hp : (sourcePath A B hbc).IsPath)
    (hc : (Walk.cons hgd (openedCycle C D hef)).IsCycle)
    (hdisj : ∀ x ∈ (sourcePath A B hbc).support,
      x ∉ (openedCycle C D hef).support) :
    (transportedPath A B C D hca hbg hfd).IsPath := by
  have hq : (openedCycle C D hef).IsPath := by simpa using hc.isPath_tail
  have hp' : (A.support ++ B.support).Nodup := by
    simpa [sourcePath, Walk.support_append, Walk.support_cons] using hp.support_nodup
  have hq' : (C.support ++ D.support).Nodup := by
    simpa [openedCycle, Walk.support_append, Walk.support_cons] using hq.support_nodup
  have hd : ∀ x ∈ A.support ++ B.support, x ∉ C.support ++ D.support := by
    simpa [sourcePath, openedCycle, Walk.support_append, Walk.support_cons] using hdisj
  rw [Walk.isPath_def]
  simp only [transportedPath, Walk.support_append, Walk.support_cons,
    List.tail_cons, Walk.support_reverse]
  simp only [List.nodup_append, List.nodup_reverse, List.mem_append,
    List.mem_reverse] at hp' hq' ⊢
  simp only [List.mem_append] at hd
  aesop

theorem transportedPath_crossingCount (color : W → V)
    (A : G.Walk a b) (B : G.Walk c z) (C : G.Walk d e) (D : G.Walk f g)
    (hbc : G.Adj b c) (hef : G.Adj e f) (hgd : G.Adj g d)
    (hca : G.Adj c a) (hbg : G.Adj b g) (hfd : G.Adj f d)
    (hbcM : color b ≠ color c) (hbgM : color b ≠ color g)
    (hefF : color e = color f) (hgdF : color g = color d)
    (hcaF : color c = color a) (hfdF : color f = color d) :
    crossingCount color (transportedPath A B C D hca hbg hfd) =
      crossingCount color (sourcePath A B hbc) +
      crossingCount color (Walk.cons hgd (openedCycle C D hef)) := by
  classical
  simp only [transportedPath, sourcePath, openedCycle, crossingCount_append,
    crossingCount_reverse, count_cons_F color _ _ hefF,
    count_cons_F color _ _ hgdF, count_cons_F color _ _ hcaF,
    count_cons_F color _ _ hfdF, count_cons_M color _ _ hbcM,
    count_cons_M color _ _ hbgM]
  omega

theorem transportedPath_support
    (A : G.Walk a b) (B : G.Walk c z) (C : G.Walk d e) (D : G.Walk f g)
    (hbc : G.Adj b c) (hef : G.Adj e f) (hgd : G.Adj g d)
    (hca : G.Adj c a) (hbg : G.Adj b g) (hfd : G.Adj f d) (x : W) :
    x ∈ (transportedPath A B C D hca hbg hfd).support ↔
      x ∈ (sourcePath A B hbc).support ∨
      x ∈ (Walk.cons hgd (openedCycle C D hef)).support := by
  have hg : g ∈ D.support := D.end_mem_support
  simp only [transportedPath, sourcePath, openedCycle, Walk.support_append,
    Walk.support_cons, List.tail_cons, Walk.support_reverse,
    List.mem_append, List.mem_reverse, List.mem_cons]
  aesop

/-- A globally ordered three-edge surgery transports a defect and absorbs
a disjoint cycle, with no matching-edge loss. Existence of its chords and
the required global order is a separate obligation. -/
theorem defect_transport_absorption (color : W → V)
    (A : G.Walk a b) (B : G.Walk c z) (C : G.Walk d e) (D : G.Walk f g)
    (hbc : G.Adj b c) (hef : G.Adj e f) (hgd : G.Adj g d)
    (hca : G.Adj c a) (hbg : G.Adj b g) (hfd : G.Adj f d)
    (hp : (sourcePath A B hbc).IsPath)
    (hc : (Walk.cons hgd (openedCycle C D hef)).IsCycle)
    (hdisj : ∀ x ∈ (sourcePath A B hbc).support,
      x ∉ (openedCycle C D hef).support)
    (hbcM : color b ≠ color c) (hbgM : color b ≠ color g)
    (hefF : color e = color f) (hgdF : color g = color d)
    (hcaF : color c = color a) (hfdF : color f = color d) :
    ∃ r : G.Walk z e, r.IsPath ∧
      (∀ x, x ∈ r.support ↔ x ∈ (sourcePath A B hbc).support ∨
        x ∈ (Walk.cons hgd (openedCycle C D hef)).support) ∧
      crossingCount color r = crossingCount color (sourcePath A B hbc) +
        crossingCount color (Walk.cons hgd (openedCycle C D hef)) := by
  exact ⟨transportedPath A B C D hca hbg hfd,
    transportedPath_isPath A B C D hbc hef hgd hca hbg hfd hp hc hdisj,
    transportedPath_support A B C D hbc hef hgd hca hbg hfd,
    transportedPath_crossingCount color A B C D hbc hef hgd hca hbg hfd
      hbcM hbgM hefF hgdF hcaF hfdF⟩

#print axioms transportedPath_isPath
#print axioms transportedPath_crossingCount
#print axioms defect_transport_absorption
end GillibertFairTraversal.C5DefectTransport
