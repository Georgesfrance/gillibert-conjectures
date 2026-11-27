import TriangleTraceabilityRotation

namespace GillibertFairTraversal.C5Augmentation
open SimpleGraph TriangleTraceability

variable {W V : Type*} [DecidableEq W] [DecidableEq V] {G : SimpleGraph W}
variable {z y w v u s t x : W}

omit [DecidableEq W] in
private theorem crossingCount_cons_same (f : W → V) {a b c : W}
    (h : G.Adj a b) (p : G.Walk b c) (he : f a = f b) :
    crossingCount f (Walk.cons h p) = crossingCount f p := by
  simp [crossingCount, Walk.edges_cons, he]

omit [DecidableEq W] in
private theorem crossingCount_cons_cross (f : W → V) {a b c : W}
    (h : G.Adj a b) (p : G.Walk b c) (he : f a ≠ f b) :
    crossingCount f (Walk.cons h p) = crossingCount f p + 1 := by
  simp [crossingCount, Walk.edges_cons, he]

def sourcePath (A : G.Walk z y) (B : G.Walk w v)
    (C : G.Walk u s) (D : G.Walk t x)
    (hyw : G.Adj y w) (hvu : G.Adj v u) (hst : G.Adj s t) : G.Walk z x :=
  A.append (Walk.cons hyw (B.append (Walk.cons hvu (C.append (Walk.cons hst D)))))

/-- The actual global three-edge exchange found in the C5 investigation.
Its order of segments is essential; arbitrary local switches do not suffice. -/
def exchangedPath (A : G.Walk z y) (B : G.Walk w v)
    (C : G.Walk u s) (D : G.Walk t x)
    (hsw : G.Adj s w) (hvz : G.Adj v z) (hyx : G.Adj y x) : G.Walk u t :=
  C.append (Walk.cons hsw (B.append (Walk.cons hvz (A.append (Walk.cons hyx D.reverse)))))

theorem exchangedPath_isHamiltonian
    (A : G.Walk z y) (B : G.Walk w v) (C : G.Walk u s) (D : G.Walk t x)
    (hyw : G.Adj y w) (hvu : G.Adj v u) (hst : G.Adj s t)
    (hsw : G.Adj s w) (hvz : G.Adj v z) (hyx : G.Adj y x)
    (hp : (sourcePath A B C D hyw hvu hst).IsHamiltonian) :
    (exchangedPath A B C D hsw hvz hyx).IsHamiltonian := by
  intro r
  have hc := hp r
  simp only [sourcePath, exchangedPath, Walk.support_append, Walk.support_cons,
    List.tail_cons, Walk.support_reverse, List.count_append, List.count_reverse] at hc ⊢
  omega

theorem exchangedPath_crossingCount_decreases (f : W → V)
    (A : G.Walk z y) (B : G.Walk w v) (C : G.Walk u s) (D : G.Walk t x)
    (hyw : G.Adj y w) (hvu : G.Adj v u) (hst : G.Adj s t)
    (hsw : G.Adj s w) (hvz : G.Adj v z) (hyx : G.Adj y x)
    (hywF : f y = f w) (hvuM : f v ≠ f u) (hstM : f s ≠ f t)
    (hswF : f s = f w) (hvzF : f v = f z) (hyxM : f y ≠ f x) :
    crossingCount f (exchangedPath A B C D hsw hvz hyx) + 1 =
      crossingCount f (sourcePath A B C D hyw hvu hst) := by
  simp only [sourcePath, exchangedPath, crossingCount_append,
    crossingCount_cons_same f _ _ hywF, crossingCount_cons_same f _ _ hswF,
    crossingCount_cons_same f _ _ hvzF, crossingCount_cons_cross f _ _ hvuM,
    crossingCount_cons_cross f _ _ hstM, crossingCount_cons_cross f _ _ hyxM,
    crossingCount_reverse]
  omega

/-- A fully constructed Hamiltonian path with one fewer crossing edge.
In the C5 application crossings are exactly the external matching edges.
This is conditional on the displayed global path order and chords; it does
not assert that vertex transitivity forces that configuration. -/
theorem three_edge_augmentation (f : W → V)
    (A : G.Walk z y) (B : G.Walk w v) (C : G.Walk u s) (D : G.Walk t x)
    (hyw : G.Adj y w) (hvu : G.Adj v u) (hst : G.Adj s t)
    (hsw : G.Adj s w) (hvz : G.Adj v z) (hyx : G.Adj y x)
    (hp : (sourcePath A B C D hyw hvu hst).IsHamiltonian)
    (hywF : f y = f w) (hvuM : f v ≠ f u) (hstM : f s ≠ f t)
    (hswF : f s = f w) (hvzF : f v = f z) (hyxM : f y ≠ f x) :
    ∃ q : G.Walk u t, q.IsHamiltonian ∧
      crossingCount f q + 1 = crossingCount f (sourcePath A B C D hyw hvu hst) := by
  refine ⟨exchangedPath A B C D hsw hvz hyx,?_,?_⟩
  · exact exchangedPath_isHamiltonian A B C D hyw hvu hst hsw hvz hyx hp
  · exact exchangedPath_crossingCount_decreases f A B C D hyw hvu hst hsw hvz hyx
      hywF hvuM hstM hswF hvzF hyxM

#print axioms three_edge_augmentation
end GillibertFairTraversal.C5Augmentation
