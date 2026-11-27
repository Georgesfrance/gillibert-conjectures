import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- In a connected VT graph, trivial local stabilizer action at one
vertex forces the entire automorphism action to be free. -/
theorem automorphism_action_free_of_trivial_local_stabilizer
    {V : Type*} (G : SimpleGraph V) (hG : G.Connected)
    (hVT : ∀ x y, ∃ τ : G ≃g G, τ x = y) (u : V)
    (hlocal : ∀ σ : G ≃g G, σ u = u → ∀ y, G.Adj u y → σ y = y) :
    ∀ (φ : G ≃g G) x, φ x = x → ∀ y, φ y = y := by
  have hlocalAll : ∀ (φ : G ≃g G) x, φ x = x → ∀ y, G.Adj x y → φ y = y := by
    intro φ x hx y hxy
    obtain ⟨τ,hτ⟩ := hVT u x
    let σ := (τ.trans φ).trans τ.symm
    have hσ : σ u = u := by
      change τ.symm (φ (τ u)) = u
      rw [hτ,hx,← hτ]
      exact τ.symm_apply_apply u
    have hAdj : G.Adj u (τ.symm y) := by
      have hh := τ.symm.map_rel_iff.mpr hxy
      simpa only [← hτ,τ.symm_apply_apply] using hh
    have hh := hlocal σ hσ (τ.symm y) hAdj
    change τ.symm (φ (τ (τ.symm y))) = τ.symm y at hh
    have he := congrArg τ hh
    simpa only [τ.apply_symm_apply] using he
  intro φ x hx y
  obtain ⟨p⟩ := hG.preconnected x y
  have hwalk : ∀ {a b} (q : G.Walk a b), φ a = a → φ b = b := by
    intro a b q
    induction q with
    | nil => exact id
    | @cons a b c hab q ih =>
      intro ha
      exact ih (hlocalAll φ a ha b hab)
  exact hwalk p hx

/-- A genuinely nontrivial vertex stabilizer supplies local movement at
every chosen root, though the moving automorphism may be a different one. -/
theorem nontrivial_stabilizer_supplies_moved_neighbour
    {V : Type*} (G : SimpleGraph V) (hG : G.Connected)
    (hVT : ∀ x y, ∃ τ : G ≃g G, τ x = y)
    (φ : G ≃g G) (v w : V) (hv : φ v = v) (hw : φ w ≠ w) (u : V) :
    ∃ σ : G ≃g G, σ u = u ∧ ∃ y, G.Adj u y ∧ σ y ≠ y := by
  classical
  by_contra h
  apply hw
  apply automorphism_action_free_of_trivial_local_stabilizer G hG hVT u ?_ φ v hv w
  intro σ hσ y hy
  by_contra hmove
  exact h ⟨σ,hσ,y,hy,hmove⟩

#print axioms automorphism_action_free_of_trivial_local_stabilizer
#print axioms nontrivial_stabilizer_supplies_moved_neighbour
end GillibertGeodesicDeletion
