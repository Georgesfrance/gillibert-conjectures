import TwoWeightedOrbitWalkFairness

/-! Assembly lemmas for the even GP construction. Concrete paths and
automorphisms must still be supplied by the actual graph modules. -/
namespace GillibertFairTraversal
open SimpleGraph

theorem hamiltonian_walkSeedEdges_card
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a b : V}
    (p : G.Walk a b) (hp : p.IsHamiltonian) :
    (walkSeedEdges G p).card = Fintype.card V - 1 := by
  classical
  have himage : (walkSeedEdges G p).image Subtype.val = p.edges.toFinset := by
    ext e
    constructor
    · intro he
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp hx).2
    · intro he
      have he' := List.mem_toFinset.mp he
      exact Finset.mem_image.mpr
        ⟨⟨e,p.edges_subset_edgeSet he'⟩,Finset.mem_filter.mpr ⟨by simp,he'⟩,rfl⟩
  have hcard := congrArg Finset.card himage
  rw [Finset.card_image_of_injective _ Subtype.val_injective,
    List.toFinset_card_of_nodup hp.isPath.isTrail.edges_nodup,
    Walk.length_edges,hp.length_eq] at hcard
  exact hcard

theorem seed_complement_profile {E : Type} [Fintype E] [DecidableEq E]
    (S F : Finset E) : (S ∩ F).card + (S ∩ Fᶜ).card = S.card := by
  classical
  have hdis : Disjoint (S ∩ F) (S ∩ Fᶜ) := by
    simp only [Finset.disjoint_left,Finset.mem_inter,Finset.mem_compl]
    tauto
  have hunion : (S ∩ F) ∪ (S ∩ Fᶜ) = S := by
    ext e
    simp only [Finset.mem_union,Finset.mem_inter,Finset.mem_compl]
    tauto
  rw [← Finset.card_union_of_disjoint hdis,hunion]

theorem seed_inter_card_of_containment
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a b : V}
    (p : G.Walk a b) (F : Finset G.edgeSet)
    (hcontains : ∀ e ∈ F,e.val ∈ p.edges) :
    ((walkSeedEdges G p) ∩ F).card = F.card := by
  classical
  have hsub : F ⊆ walkSeedEdges G p := by
    intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hcontains e he⟩
  rw [Finset.inter_eq_right.mpr hsub]

theorem even_gp_profile_balance (n : ℕ) (hn : 4 ≤ n) :
    (2*n)*((n+1)*1+(2*n-4)*n) =
      n*((n+1)*(2*n-2)+(2*n-4)*(n-1)) := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hn
  subst n
  have h₀ : 2*(4+t)-4 = 4+2*t := by omega
  have h₁ : 2*(4+t)-2 = 6+2*t := by omega
  have h₂ : 4+t-1 = 3+t := by omega
  rw [h₀,h₁,h₂]
  ring

/-- Exact finite-family conclusion from the two concrete GP seed profiles.
No transitivity or path existence is inferred from the numerical profiles. -/
theorem fair_of_even_gp_orbit_profiles
    {V Γ : Type} [Fintype V] [DecidableEq V] [Group Γ] [Fintype Γ]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (ρ : Γ →* (G ≃g G)) (F : Finset G.edgeSet)
    (n : ℕ) (hn : 4 ≤ n) (hvertices : Fintype.card V = 2*n)
    (hFcard : F.card=n) (hCcard : Fᶜ.card=2*n)
    {a₀ b₀ a₁ b₁ : V} (p₀ : G.Walk a₀ b₀) (p₁ : G.Walk a₁ b₁)
    (hp₀ : p₀.IsHamiltonian) (hp₁ : p₁.IsHamiltonian)
    (hlow : ((walkSeedEdges G p₀)∩F).card=1)
    (hhigh : ((walkSeedEdges G p₁)∩F).card=n)
    (hstable : ∀ (g : Γ) e,(ρ g).mapEdgeSet e ∈ F ↔ e ∈ F)
    (htransF : ∀ x ∈ F,∀ y ∈ F,∃ g : Γ,(ρ g).mapEdgeSet x=y)
    (htransC : ∀ x ∈ Fᶜ,∀ y ∈ Fᶜ,∃ g : Γ,(ρ g).mapEdgeSet x=y) : Fair G := by
  classical
  have hrow₀ := hamiltonian_walkSeedEdges_card G p₀ hp₀
  have hrow₁ := hamiltonian_walkSeedEdges_card G p₁ hp₁
  rw [hvertices] at hrow₀ hrow₁
  have hsplit₀ := seed_complement_profile (walkSeedEdges G p₀) F
  have hsplit₁ := seed_complement_profile (walkSeedEdges G p₁) F
  have hc₀ : ((walkSeedEdges G p₀)∩Fᶜ).card=2*n-2 := by omega
  have hc₁ : ((walkSeedEdges G p₁)∩Fᶜ).card=n-1 := by omega
  have hs : (walkSeedEdges G p₀).Nonempty := by
    apply Finset.card_pos.mp
    omega
  apply fair_of_balanced_two_weighted_orbit_paths G ρ F p₀ p₁ hp₀ hp₁
    (n+1) (2*n-4) (by omega)
    (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
    hs hstable htransF htransC
  rw [hCcard,hFcard,hlow,hhigh,hc₀,hc₁]
  exact even_gp_profile_balance n hn

#print axioms hamiltonian_walkSeedEdges_card
#print axioms seed_complement_profile
#print axioms seed_inter_card_of_containment
#print axioms even_gp_profile_balance
#print axioms fair_of_even_gp_orbit_profiles
end GillibertFairTraversal
