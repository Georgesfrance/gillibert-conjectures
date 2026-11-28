import Mathlib

namespace GillibertFairTraversal
open SimpleGraph
variable {W Γ : Type*} [Group Γ] (G : SimpleGraph W)

/-- The actual action on graph edges induced by a group of automorphisms. -/
@[instance_reducible]
def autEdgeAction (ρ : Γ →* (G ≃g G)) : MulAction Γ G.edgeSet where
  smul g e := (ρ g).mapEdgeSet e
  one_smul e := by
    change (ρ 1).mapEdgeSet e = e
    apply Subtype.ext
    rcases e with ⟨e,he⟩
    induction e using Sym2.ind with
    | _ u v => simp [Iso.mapEdgeSet, Hom.mapEdgeSet]
  mul_smul g h e := by
    change (ρ (g*h)).mapEdgeSet e = (ρ g).mapEdgeSet ((ρ h).mapEdgeSet e)
    apply Subtype.ext
    rcases e with ⟨e,he⟩
    induction e using Sym2.ind with
    | _ u v => simp [Iso.mapEdgeSet, Hom.mapEdgeSet, map_mul]

variable [Fintype G.edgeSet] [DecidableEq W]

/-- The edge-subtype seed attached to a genuine walk. -/
def walkSeedEdges {a b : W} (p : G.Walk a b) : Finset G.edgeSet :=
  Finset.univ.filter fun e => e.val ∈ p.edges

variable (ρ : Γ →* (G ≃g G))
omit [Fintype G.edgeSet] [DecidableEq W] in
theorem autEdgeAction_val (g : Γ) (e : G.edgeSet) :
    letI := autEdgeAction G ρ
    (g • e : G.edgeSet).val = e.val.map (ρ g) := rfl

/-- Membership in the actual mapped walk is the inverse-action membership
used in finite group averaging. -/
theorem mem_mapped_walk_edges_iff {a b : W} (p : G.Walk a b)
    (g : Γ) (e : G.edgeSet) :
    letI := autEdgeAction G ρ
    e.val ∈ (p.map (ρ g).toHom).edges ↔ g⁻¹ • e ∈ walkSeedEdges G p := by
  let _ : MulAction Γ G.edgeSet := autEdgeAction G ρ
  classical
  rw [Walk.edges_map]
  constructor
  · intro he
    obtain ⟨e₀,he₀,hmap⟩ := List.mem_map.mp he
    let e' : G.edgeSet := ⟨e₀,p.edges_subset_edgeSet he₀⟩
    have heq : g • e' = e := Subtype.ext hmap
    rw [← heq, inv_smul_smul]
    simp only [walkSeedEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    exact he₀
  · intro he
    have he' : (g⁻¹ • e : G.edgeSet).val ∈ p.edges := by
      simpa only [walkSeedEdges, Finset.mem_filter, Finset.mem_univ, true_and] using he
    apply List.mem_map.mpr
    refine ⟨(g⁻¹ • e : G.edgeSet).val,he',?_⟩
    exact congrArg Subtype.val (smul_inv_smul g e)

omit [Fintype G.edgeSet] in
theorem mapped_walk_isHamiltonian {a b : W} (p : G.Walk a b)
    (hp : p.IsHamiltonian) (g : Γ) : (p.map (ρ g).toHom).IsHamiltonian :=
  hp.map (ρ g).toHom (ρ g).bijective

#print axioms autEdgeAction
#print axioms mem_mapped_walk_edges_iff
#print axioms mapped_walk_isHamiltonian
end GillibertFairTraversal
