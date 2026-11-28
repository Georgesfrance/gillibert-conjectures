import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

namespace GillibertGeodesicDeletion
open SimpleGraph

theorem graph_isHamiltonian_of_bijective_hom
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {G : SimpleGraph A} {H : SimpleGraph B} (f : G →g H)
    (hf : Function.Bijective f) (hG : G.IsHamiltonian) : H.IsHamiltonian := by
  intro hcard
  have heq := Fintype.card_congr (Equiv.ofBijective f hf)
  obtain ⟨a,p,hp⟩ := hG (by omega)
  exact ⟨f a,p.map f,hp.map hf⟩

/-- The isomorphism is on the ACTUAL induced complements of a walk and
its image; equality of forbidden support is proved from support_map. -/
def walkComplementIso
    {A B : Type*} {G : SimpleGraph A} {H : SimpleGraph B}
    (φ : G ≃g H) {a b : A} (p : G.Walk a b) :
    G.induce {z | z ∉ p.support} ≃g H.induce {z | z ∉ (p.map φ.toHom).support} := by
  classical
  let q := p.map φ.toHom
  have hmem (z : A) : φ z ∈ q.support ↔ z ∈ p.support := by
    change φ z ∈ (p.map φ.toHom).support ↔ _
    rw [Walk.support_map]
    constructor
    · intro hz
      obtain ⟨w,hw,he⟩ := List.mem_map.mp hz
      exact φ.injective he ▸ hw
    · intro hz
      exact List.mem_map.mpr ⟨z,hz,rfl⟩
  let E : {z : A | z ∉ p.support} ≃ {z : B | z ∉ q.support} :=
    { toFun := fun z => ⟨φ z.val,fun h => z.property ((hmem z.val).mp h)⟩
      invFun := fun z => ⟨φ.symm z.val,by
        intro h
        apply z.property
        have hh := (hmem (φ.symm z.val)).mpr h
        simpa only [φ.apply_symm_apply] using hh⟩
      left_inv := by intro z; apply Subtype.ext; exact φ.symm_apply_apply z.val
      right_inv := by intro z; apply Subtype.ext; exact φ.apply_symm_apply z.val }
  exact
    { toEquiv := E
      map_rel_iff' := by
        intro z w
        change H.Adj (φ z.val) (φ w.val) ↔ G.Adj z.val w.val
        exact φ.map_rel_iff }

theorem walk_complement_isHamiltonian_map_iso
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {G : SimpleGraph A} {H : SimpleGraph B} (φ : G ≃g H)
    {a b : A} (p : G.Walk a b)
    (hG : (G.induce {z | z ∉ p.support}).IsHamiltonian) :
    (H.induce {z | z ∉ (p.map φ.toHom).support}).IsHamiltonian := by
  classical
  let e := walkComplementIso φ p
  exact graph_isHamiltonian_of_bijective_hom e.toHom e.bijective hG

#print axioms graph_isHamiltonian_of_bijective_hom
#print axioms walk_complement_isHamiltonian_map_iso
end GillibertGeodesicDeletion
