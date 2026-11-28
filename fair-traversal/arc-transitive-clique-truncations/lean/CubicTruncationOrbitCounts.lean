import AutEdgeAction
import CubicTruncationTwoPaths

namespace GillibertFairTraversal
open SimpleGraph Finset

section Generic
variable {W : Type*} [DecidableEq W] (G : SimpleGraph W) [Fintype G.edgeSet]

theorem edge_subtype_class_card (R : Sym2 W → Prop) [DecidablePred R] :
    (Finset.univ.filter fun e : G.edgeSet => R e.val).card =
      (G.edgeFinset.filter R).card := by
  classical
  let S := Finset.univ.filter fun e : G.edgeSet => R e.val
  have himage : S.image Subtype.val = G.edgeFinset.filter R := by
    ext e
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨⟨e,he⟩,hr,rfl⟩
      exact ⟨he,hr⟩
    · rintro ⟨he,hr⟩
      exact ⟨⟨e,he⟩,hr,rfl⟩
  rw [← himage, Finset.card_image_of_injective _ Subtype.val_injective]

theorem walkSeedEdges_inter_class_card {a b : W} (p : G.Walk a b)
    (R : Sym2 W → Prop) [DecidablePred R] :
    (walkSeedEdges G p ∩ (Finset.univ.filter fun e : G.edgeSet => R e.val)).card =
      (p.edges.toFinset.filter R).card := by
  classical
  let S := walkSeedEdges G p ∩ (Finset.univ.filter fun e : G.edgeSet => R e.val)
  have himage : S.image Subtype.val = p.edges.toFinset.filter R := by
    ext e
    simp only [S, walkSeedEdges, Finset.mem_image, Finset.mem_inter,
      Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    constructor
    · rintro ⟨⟨e,he⟩,⟨hp,hr⟩,rfl⟩
      exact ⟨hp,hr⟩
    · rintro ⟨hp,hr⟩
      exact ⟨⟨e,p.edges_subset_edgeSet hp⟩,⟨hp,hr⟩,rfl⟩
  rw [← himage, Finset.card_image_of_injective _ Subtype.val_injective]

theorem walkSeedEdges_card {a b : W} (p : G.Walk a b) (hp : p.IsTrail) :
    (walkSeedEdges G p).card = p.length := by
  have h := walkSeedEdges_inter_class_card G p (fun _ => True)
  simpa only [Finset.filter_true, Finset.inter_univ,
    List.toFinset_card_of_nodup hp.edges_nodup, Walk.length_edges] using h

theorem card_inter_class_add_compl (S F : Finset G.edgeSet) :
    (S ∩ F).card + (S ∩ Fᶜ).card = S.card := by
  classical
  have hd : Disjoint (S ∩ F) (S ∩ Fᶜ) := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    exact (Finset.mem_compl.mp (Finset.mem_inter.mp hf).2) (Finset.mem_inter.mp he).2
  have hu : S ∩ F ∪ S ∩ Fᶜ = S := by ext e; simp; tauto
  rw [← Finset.card_union_of_disjoint hd, hu]
end Generic

variable {V : Type} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj]

def truncationExternalClass : Finset (cliqueTruncation H).edgeSet :=
  Finset.univ.filter fun e => crossesBlocks (fun a : H.Dart => a.fst) e.val

theorem truncationExternalClass_card :
    (truncationExternalClass H).card =
      ((cliqueTruncation H).edgeFinset.filter fun e => crossesBlocks (fun a : H.Dart => a.fst) e).card :=
  edge_subtype_class_card _ _

theorem cubic_truncation_edge_class_ratio (hreg : ∀ v, H.degree v = 3) :
    Fintype.card (cliqueTruncation H).edgeSet = 3 * (truncationExternalClass H).card := by
  have h := cliqueTruncation_card_edges H 3 hreg
  change (cliqueTruncation H).edgeFinset.card = 3 *
    ((cliqueTruncation H).edgeFinset.filter fun e => crossesBlocks (fun a : H.Dart => a.fst) e).card at h
  rw [← truncationExternalClass_card] at h
  have hc := edge_subtype_class_card (cliqueTruncation H) (fun _ => True)
  simp only [Finset.filter_true, Finset.card_univ] at hc
  exact hc.trans h

theorem cubic_truncation_compl_class_ratio (hreg : ∀ v, H.degree v = 3) :
    (truncationExternalClass H)ᶜ.card = 2 * (truncationExternalClass H).card := by
  have hsum := card_inter_class_add_compl (cliqueTruncation H) Finset.univ (truncationExternalClass H)
  simp only [Finset.univ_inter, Finset.card_univ] at hsum
  have hr := cubic_truncation_edge_class_ratio H hreg
  omega

theorem truncation_seed_external_count {a b : H.Dart}
    (p : (cliqueTruncation H).Walk a b) (hp : p.IsHamiltonian) :
    (walkSeedEdges (cliqueTruncation H) p ∩ truncationExternalClass H).card =
      blockTransitions (fun a : H.Dart => a.fst) p := by
  rw [truncationExternalClass, walkSeedEdges_inter_class_card]
  exact (blockTransitions_eq_filtered_card _ p hp.isPath.isTrail).symm

theorem cubic_two_paths_exact_balance (hreg : ∀ v, H.degree v = 3)
    {a₀ b₀ a₁ b₁ : H.Dart}
    (p₀ : (cliqueTruncation H).Walk a₀ b₀) (p₁ : (cliqueTruncation H).Walk a₁ b₁)
    (hp₀ : p₀.IsHamiltonian) (hp₁ : p₁.IsHamiltonian)
    (hc₀ : blockTransitions (fun a : H.Dart => a.fst) p₀ = Fintype.card V - 1)
    (hc₁ : blockTransitions (fun a : H.Dart => a.fst) p₁ = Fintype.card V) :
    (truncationExternalClass H)ᶜ.card *
        ((walkSeedEdges (cliqueTruncation H) p₀ ∩ truncationExternalClass H).card +
          2 * (walkSeedEdges (cliqueTruncation H) p₁ ∩ truncationExternalClass H).card) =
      (truncationExternalClass H).card *
        ((walkSeedEdges (cliqueTruncation H) p₀ ∩ (truncationExternalClass H)ᶜ).card +
          2 * (walkSeedEdges (cliqueTruncation H) p₁ ∩ (truncationExternalClass H)ᶜ).card) := by
  have h₀ := truncation_seed_external_count H p₀ hp₀
  have h₁ := truncation_seed_external_count H p₁ hp₁
  have hs₀ := card_inter_class_add_compl (cliqueTruncation H)
    (walkSeedEdges (cliqueTruncation H) p₀) (truncationExternalClass H)
  have hs₁ := card_inter_class_add_compl (cliqueTruncation H)
    (walkSeedEdges (cliqueTruncation H) p₁) (truncationExternalClass H)
  rw [walkSeedEdges_card _ p₀ hp₀.isPath.isTrail, hp₀.length_eq,
    cliqueTruncation_card_vertices H 3 hreg] at hs₀
  rw [walkSeedEdges_card _ p₁ hp₁.isPath.isTrail, hp₁.length_eq,
    cliqueTruncation_card_vertices H 3 hreg] at hs₁
  rw [h₀,h₁,hc₀,hc₁,cubic_truncation_compl_class_ratio H hreg]
  rw [h₀,hc₀] at hs₀
  rw [h₁,hc₁] at hs₁
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨a₀.fst⟩
  have hc : Fintype.card V - 1 + 1 = Fintype.card V := by omega
  have he : 3 * Fintype.card V - 1 + 1 = 3 * Fintype.card V := by omega
  nlinarith

#print axioms cubic_two_paths_exact_balance

theorem truncationExternalClass_nonempty (a : H.Dart) :
    (truncationExternalClass H).Nonempty := by
  let e : (cliqueTruncation H).edgeSet := ⟨s(a,a.symm),Or.inr rfl⟩
  refine ⟨e,?_⟩
  simp only [truncationExternalClass, Finset.mem_filter, Finset.mem_univ, true_and]
  change ¬ a.fst = a.snd
  exact a.fst_ne_snd

theorem truncationInternalClass_nonempty (hreg : ∀ v, H.degree v = 3) (a : H.Dart) :
    (truncationExternalClass H)ᶜ.Nonempty := by
  classical
  obtain ⟨u,hne,hu⟩ := TriangleTraceability.cubic_dart_other H hreg a
  let e : (cliqueTruncation H).edgeSet := ⟨s(a,u),Or.inl ⟨hu.symm,hne.symm⟩⟩
  refine ⟨e,?_⟩
  simp only [Finset.mem_compl, truncationExternalClass, Finset.mem_filter,
    Finset.mem_univ, true_and]
  change ¬ ¬ a.fst = u.fst
  exact not_not.mpr hu.symm

theorem cubic_hamiltonian_seed_nonempty (hreg : ∀ v, H.degree v = 3)
    {a b : H.Dart} (p : (cliqueTruncation H).Walk a b) (hp : p.IsHamiltonian) :
    (walkSeedEdges (cliqueTruncation H) p).Nonempty := by
  apply Finset.card_pos.mp
  rw [walkSeedEdges_card _ p hp.isPath.isTrail]
  exact TriangleTraceability.cubic_hamiltonian_length_pos H hreg p hp

#print axioms truncationInternalClass_nonempty
end GillibertFairTraversal
