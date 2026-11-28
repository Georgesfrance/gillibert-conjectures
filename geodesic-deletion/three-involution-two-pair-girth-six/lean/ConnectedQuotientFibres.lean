import Mathlib

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Connectivity lifts from a quotient when every fibre is connected
and every quotient edge has an actual edge joining its fibres. Internal
edges may collapse, so the projection need not be a graph homomorphism. -/
theorem connected_of_connected_quotient_fibres
    {V B : Type*} (G : SimpleGraph V) (H : SimpleGraph B) (π : V → B)
    (hH : H.Connected)
    (hF : ∀ b, (G.induce {x | π x = b}).Connected)
    (hLift : ∀ a b, H.Adj a b → ∃ u v, π u = a ∧ π v = b ∧ G.Adj u v) :
    G.Connected := by
  have same (u v : V) (he : π u = π v) : G.Reachable u v := by
    let f : G.induce {x | π x = π v} →g G :=
      { toFun := Subtype.val, map_rel' := by intro x y h; exact h }
    exact ((hF (π v)).preconnected ⟨u,he⟩ ⟨v,rfl⟩).map f
  have lift : ∀ {a b : B} (p : H.Walk a b) (u v : V),
      π u = a → π v = b → G.Reachable u v := by
    intro a b p
    induction p with
    | nil =>
      intro u v hu hv
      exact same u v (hu.trans hv.symm)
    | @cons a b c hab p ih =>
      intro u v hu hv
      obtain ⟨s,t,hs,ht,hst⟩ := hLift a b hab
      exact (same u s (hu.trans hs.symm)).trans (hst.reachable.trans (ih t v ht hv))
  obtain ⟨b⟩ := hH.nonempty
  obtain ⟨u⟩ := (hF b).nonempty
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨u.val,?_⟩
  intro v
  obtain ⟨p⟩ := hH.preconnected (π u.val) (π v)
  exact lift p u.val v rfl rfl

#print axioms connected_of_connected_quotient_fibres
end GillibertGeodesicDeletion
