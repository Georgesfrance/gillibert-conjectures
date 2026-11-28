import TruncationReduction
import TriangleBlockIntervals

namespace GillibertFairTraversal.TriangleTraceability
open SimpleGraph

/-- Contracting contiguous block visits cannot repeat a projected vertex. -/
theorem projectedWalk_isPath_of_intervals
    {W V : Type*} [DecidableEq V] {G : SimpleGraph W} {H : SimpleGraph V}
    (f : W → V)
    (hmap : ∀ {a b : W}, G.Adj a b → f a = f b ∨ H.Adj (f a) (f b))
    {a b : W} (p : G.Walk a b)
    (hinterval : ∀ i j k : ℕ, i ≤ j → j ≤ k → k ≤ p.length →
      f (p.getVert i) = f (p.getVert k) → f (p.getVert j) = f (p.getVert i)) :
    (projectedWalk f hmap p).IsPath := by
  rw [Walk.isPath_def]
  revert hinterval
  induction p with
  | nil => intro _; simp [projectedWalk]
  | @cons a v b hadj p ih =>
    intro hinterval
    have ht : ∀ i j k : ℕ, i ≤ j → j ≤ k → k ≤ p.length →
        f (p.getVert i) = f (p.getVert k) → f (p.getVert j) = f (p.getVert i) := by
      intro i j k hij hjk hk heq
      have h := hinterval (i+1) (j+1) (k+1) (by omega) (by omega)
        (by simp; omega) (by simpa using heq)
      simpa using h
    by_cases heq : f a = f v
    · simpa [projectedWalk, heq] using ih ht
    · simp only [projectedWalk, dif_neg heq, Walk.support_cons, List.nodup_cons]
      refine ⟨?_, ih ht⟩
      intro hmem
      obtain ⟨x, hx, hfx⟩ := (mem_projectedWalk_support f hmap p (f a)).mp hmem
      obtain ⟨t, rfl, htlen⟩ := Walk.mem_support_iff_exists_getVert.mp hx
      have h := hinterval 0 1 (t+1) (by omega) (by omega)
        (by simp; omega) (by simpa using hfx.symm)
      exact heq (by simpa using h.symm)

/-- A surjective block projection of a Hamiltonian path with interval visits
is a genuine Hamiltonian path, without a separately assumed length bound. -/
theorem projectedWalk_isHamiltonian_of_intervals
    {W V : Type*} [Fintype V] [DecidableEq W] [DecidableEq V]
    {G : SimpleGraph W} {H : SimpleGraph V}
    (f : W → V) (hsurj : Function.Surjective f)
    (hmap : ∀ {a b : W}, G.Adj a b → f a = f b ∨ H.Adj (f a) (f b))
    {a b : W} (p : G.Walk a b) (hp : p.IsHamiltonian)
    (hinterval : ∀ i j k : ℕ, i ≤ j → j ≤ k → k ≤ p.length →
      f (p.getVert i) = f (p.getVert k) → f (p.getVert j) = f (p.getVert i)) :
    (projectedWalk f hmap p).IsHamiltonian := by
  classical
  have hpath := projectedWalk_isPath_of_intervals f hmap p hinterval
  have hmem (y : V) : y ∈ (projectedWalk f hmap p).support := by
    obtain ⟨x, rfl⟩ := hsurj y
    exact (mem_projectedWalk_support f hmap p (f x)).mpr ⟨x, hp.mem_support x, rfl⟩
  intro y
  exact List.count_eq_one_of_mem ((projectedWalk f hmap p).isPath_def.mp hpath) (hmem y)

#print axioms projectedWalk_isPath_of_intervals
#print axioms projectedWalk_isHamiltonian_of_intervals
end GillibertFairTraversal.TriangleTraceability
