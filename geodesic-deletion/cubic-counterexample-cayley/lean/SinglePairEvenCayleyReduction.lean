import SinglePairEvenFreeActionReduction
import Mathlib.Combinatorics.SimpleGraph.Cayley

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Evaluation at one vertex identifies a graph with the Cayley graph
of its FULL automorphism group whenever that action is transitive and free. -/
noncomputable def free_transitive_action_cayley_iso
    {V : Type*} (G : SimpleGraph V)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (hfree : ∀ (φ : G ≃g G) (u : V), φ u = u → ∀ x, φ x = x)
    (u : V) :
    (SimpleGraph.mulCayley {φ : G ≃g G | G.Adj u (φ u)}) ≃g G := by
  classical
  have hinj : Function.Injective (fun φ : G ≃g G => φ u) := by
    intro φ ψ h
    change φ u = ψ u at h
    have hfix : (ψ⁻¹ * φ) u = u := by
      change ψ.symm (φ u) = u
      rw [h]
      simp
    ext x
    have hh := congrArg ψ (hfree (ψ⁻¹ * φ) u hfix x)
    simpa using hh
  have hsurj : Function.Surjective (fun φ : G ≃g G => φ u) := fun x => hVT u x
  let e : (G ≃g G) ≃ V := Equiv.ofBijective (fun φ : G ≃g G => φ u) ⟨hinj,hsurj⟩
  refine { toEquiv := e, map_rel_iff' := ?_ }
  intro φ ψ
  change G.Adj (φ u) (ψ u) ↔
    (SimpleGraph.mulCayley {θ : G ≃g G | G.Adj u (θ u)}).Adj φ ψ
  rw [SimpleGraph.mulCayley_adj]
  constructor
  · intro h
    refine ⟨?_,Or.inl ?_⟩
    · intro he
      exact h.ne (congrArg (fun θ : G ≃g G => θ u) he)
    · change G.Adj u (φ.symm (ψ u))
      simpa using φ.symm.map_rel_iff.mpr h
  · rintro ⟨_,h | h⟩
    · change G.Adj u (φ.symm (ψ u)) at h
      simpa using φ.map_rel_iff.mpr h
    · change G.Adj u (ψ.symm (φ u)) at h
      have hh := ψ.map_rel_iff.mpr h
      simpa using hh.symm

/-- A residual single-pair even-girth counterexample is explicitly
isomorphic to a Cayley graph of its full automorphism group. -/
theorem single_pair_even_counterexample_is_cayley
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hreg : ∀ x, G.degree x = 3)
    (r : ℕ) (hr : 2 ≤ r) (hgirth : G.girth = 2*r)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (hSingle : HasSingleMinimumCyclePair G) (hbad : ¬ HasGeodesicDeletion G) (u : V) :
    Nonempty ((SimpleGraph.mulCayley {φ : G ≃g G | G.Adj u (φ u)}) ≃g G) := by
  exact ⟨free_transitive_action_cayley_iso G hVT
    (single_pair_even_counterexample_has_free_automorphism_action G hG hreg r hr hgirth
      hVT hSingle hbad) u⟩

#print axioms free_transitive_action_cayley_iso
#print axioms single_pair_even_counterexample_is_cayley
end GillibertGeodesicDeletion
