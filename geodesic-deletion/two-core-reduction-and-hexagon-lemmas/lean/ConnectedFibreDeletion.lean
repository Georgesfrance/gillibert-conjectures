import ConnectedQuotientFibres
import GenericVTNoCutVertex

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Removing a whole connected fibre leaves a connected graph when
the quotient is finite, nontrivial, connected and vertex transitive.
Every quotient edge must have an actual edge lift. -/
theorem connected_fibre_complement_of_vertex_transitive_quotient
    {V B : Type*} [Fintype B] [Nontrivial B]
    (G : SimpleGraph V) (H : SimpleGraph B) (π : V → B)
    (hH : H.Connected) (hVT : ∀ x y, ∃ φ : H ≃g H, φ x = y)
    (hF : ∀ b, (G.induce {x | π x = b}).Connected)
    (hLift : ∀ a b, H.Adj a b → ∃ u v, π u = a ∧ π v = b ∧ G.Adj u v) :
    ∀ b, (G.induce {x | π x ≠ b}).Connected := by
  intro b
  let V' := {x : V // π x ≠ b}
  let B' := {a : B // a ≠ b}
  let G' : SimpleGraph V' := G.induce {x | π x ≠ b}
  let H' : SimpleGraph B' := H.induce {a | a ≠ b}
  let π' : V' → B' := fun x => ⟨π x.val,x.property⟩
  have hHb : H'.Connected := connected_vertex_complement_of_vertex_transitive H hH hVT b
  have hf' : ∀ a, (G'.induce {x | π' x = a}).Connected := by
    intro a
    let f : G.induce {z | π z = a.val} →g G'.induce {x | π' x = a} :=
      { toFun := fun z =>
          ⟨⟨z.val,fun he => a.property (z.property.symm.trans he)⟩,
            by apply Subtype.ext; exact z.property⟩
        map_rel' := by intro x y h; exact h }
    have hs : Function.Surjective f := by
      intro z
      refine ⟨⟨z.val.val,congrArg Subtype.val z.property⟩,?_⟩
      apply Subtype.ext
      apply Subtype.ext
      rfl
    exact (hF a.val).map f hs
  have hl' : ∀ a c, H'.Adj a c → ∃ u v, π' u = a ∧ π' v = c ∧ G'.Adj u v := by
    intro a c hac
    obtain ⟨u,v,hu,hv,huv⟩ := hLift a.val c.val hac
    let u' : V' := ⟨u,fun he => a.property (hu.symm.trans he)⟩
    let v' : V' := ⟨v,fun he => c.property (hv.symm.trans he)⟩
    refine ⟨u',v',?_,?_,huv⟩
    · apply Subtype.ext
      exact hu
    · apply Subtype.ext
      exact hv
  exact connected_of_connected_quotient_fibres G' H' π' hHb hf' hl'

#print axioms connected_fibre_complement_of_vertex_transitive_quotient
end GillibertGeodesicDeletion
