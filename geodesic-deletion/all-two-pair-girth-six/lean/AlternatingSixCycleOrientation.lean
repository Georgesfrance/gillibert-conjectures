import MixedHexagonGroupRelation
import CanonicalTwoPortSeparation

namespace GillibertGeodesicDeletion
open SimpleGraph

private theorem triple_relation_rotate {H : Type*} [Group H] {a b c : H}
    (h : a*b*c = 1) : b*c*a = 1 := by
  have hh := congrArg (fun z => a⁻¹*z*a) h
  simpa only [mul_assoc,inv_mul_cancel_left,one_mul,inv_mul_cancel] using hh

/-- All six mixed sign patterns reduce by cyclic rotation to the group
identity supplied by MixedHexagonGroupRelation. -/
theorem mixed_three_signed_hexagon_forces_involution
    {H : Type*} [Group H] (m f : H) (hm : m*m = 1)
    (b0 b1 b2 : Bool) (hmix : ¬ (b0=b1 ∧ b1=b2))
    (hword : (m*(if b0 then f else f⁻¹)) * (m*(if b1 then f else f⁻¹)) *
      (m*(if b2 then f else f⁻¹)) = 1) : f*f = 1 := by
  cases b0 <;> cases b1 <;> cases b2
  · exact (hmix ⟨rfl,rfl⟩).elim
  · have hh := mixed_hexagon_relation_forces_involution m f⁻¹ hm
      (by simpa [mul_assoc] using hword)
    simpa only [mul_inv_rev,inv_inv,inv_one] using congrArg Inv.inv hh
  · have hh := mixed_hexagon_relation_forces_involution m f⁻¹ hm
      (by simpa [mul_assoc] using triple_relation_rotate (triple_relation_rotate hword))
    simpa only [mul_inv_rev,inv_inv,inv_one] using congrArg Inv.inv hh
  · exact mixed_hexagon_relation_forces_involution m f hm
      (by simpa [mul_assoc] using triple_relation_rotate hword)
  · have hh := mixed_hexagon_relation_forces_involution m f⁻¹ hm
      (by simpa [mul_assoc] using triple_relation_rotate hword)
    simpa only [mul_inv_rev,inv_inv,inv_one] using congrArg Inv.inv hh
  · exact mixed_hexagon_relation_forces_involution m f hm
      (by simpa [mul_assoc] using triple_relation_rotate (triple_relation_rotate hword))
  · exact mixed_hexagon_relation_forces_involution m f hm (by simpa [mul_assoc] using hword)
  · exact (hmix ⟨rfl,rfl⟩).elim

private theorem equivariant_map_identity_of_fixed_vertex
    {V : Type*} (G : SimpleGraph V)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (w : V → V) (heq : ∀ (φ : G ≃g G) x, w (φ x) = φ (w x))
    (u : V) (hu : w u = u) : ∀ x, w x = x := by
  intro x
  obtain ⟨φ,hφ⟩ := hVT u x
  rw [← hφ,heq φ u,hu]

/-- In an actual alternating closed six-walk, an equivariant nonmutual
factor orientation must have the same sign on all three factor steps.
The alternating step equations are explicit; no classification is assumed. -/
theorem alternating_six_closed_walk_factor_signs_coherent
    {V : Type*} (G : SimpleGraph V)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (m f : Equiv.Perm V) (hm : m*m = 1)
    (heqm : ∀ (φ : G ≃g G) x, m (φ x) = φ (m x))
    (heqf : ∀ (φ : G ≃g G) x, f (φ x) = φ (f x))
    (hfn : ∀ x, f (f x) ≠ x)
    {u : V} (c : G.Walk u u) (hlen : c.length = 6) (σ : Fin 3 → Bool)
    (hM : ∀ i : Fin 3, c.getVert (2*i.val+1) = m (c.getVert (2*i.val)))
    (hF : ∀ i : Fin 3, c.getVert (2*i.val+2) =
      (if σ i then f else f⁻¹) (c.getVert (2*i.val+1))) :
    σ 0 = σ 1 ∧ σ 1 = σ 2 := by
  let s : Bool → Equiv.Perm V := fun b => if b then f else f⁻¹
  have heqinv (φ : G ≃g G) (x : V) : f⁻¹ (φ x) = φ (f⁻¹ x) := by
    apply f.injective
    change f (f.symm (φ x)) = f (φ (f.symm x))
    rw [Equiv.apply_symm_apply,heqf φ (f.symm x),Equiv.apply_symm_apply]
  have heqs (b : Bool) (φ : G ≃g G) (x : V) : s b (φ x) = φ (s b x) := by
    cases b
    · exact heqinv φ x
    · exact heqf φ x
  let W : Equiv.Perm V := (s (σ 2)*m) * (s (σ 1)*m) * (s (σ 0)*m)
  have hWcomm (φ : G ≃g G) (x : V) : W (φ x) = φ (W x) := by
    simp only [W,Equiv.Perm.mul_apply]
    rw [heqm,heqs,heqm,heqs,heqm,heqs]
  have hm0 : c.getVert 1 = m u := by simpa using hM 0
  have hf0 : c.getVert 2 = s (σ 0) (c.getVert 1) := by simpa [s] using hF 0
  have hm1 : c.getVert 3 = m (c.getVert 2) := by simpa using hM 1
  have hf1 : c.getVert 4 = s (σ 1) (c.getVert 3) := by simpa [s] using hF 1
  have hm2 : c.getVert 5 = m (c.getVert 4) := by simpa using hM 2
  have hf2 : c.getVert 6 = s (σ 2) (c.getVert 5) := by simpa [s] using hF 2
  have hc6 : c.getVert 6 = u := by rw [← hlen,Walk.getVert_length]
  have hWfix : W u = u := by
    simp only [W,Equiv.Perm.mul_apply]
    rw [← hm0,← hf0,← hm1,← hf1,← hm2,← hf2,hc6]
  have hWid : W = 1 := by
    ext x
    exact equivariant_map_identity_of_fixed_vertex G hVT W hWcomm u hWfix x
  have hrel : (m*s (σ 2)) * (m*s (σ 1)) * (m*s (σ 0)) = 1 := by
    have hh := congrArg (fun w : Equiv.Perm V => m*w*m) hWid
    simpa only [W,mul_assoc,hm,mul_one,one_mul] using hh
  by_contra hmix
  have hmix' : ¬ (σ 2=σ 1 ∧ σ 1=σ 0) := by
    rintro ⟨h21,h10⟩
    exact hmix ⟨h10.symm,h21.symm⟩
  have hff := mixed_three_signed_hexagon_forces_involution m f hm (σ 2) (σ 1) (σ 0)
    hmix' hrel
  exact hfn u (congrArg (fun w : Equiv.Perm V => w u) hff)

#print axioms mixed_three_signed_hexagon_forces_involution
#print axioms alternating_six_closed_walk_factor_signs_coherent
end GillibertGeodesicDeletion
