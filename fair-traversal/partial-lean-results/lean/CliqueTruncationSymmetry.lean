import CubicTruncationOrbitCounts
import CliqueTruncationAutomorphisms

namespace GillibertFairTraversal
open SimpleGraph
variable {V Γ : Type} [Fintype V] [DecidableEq V] [Group Γ]
variable (H : SimpleGraph V) [DecidableRel H.Adj] (ρ : Γ →* (H ≃g H))

def liftedTruncationRepresentation : Γ →* (cliqueTruncation H ≃g cliqueTruncation H) :=
  (cliqueTruncationAutomorphismHom H).comp ρ

theorem lifted_external_class_stable (g : Γ) (e : (cliqueTruncation H).edgeSet) :
    ((liftedTruncationRepresentation H ρ g).mapEdgeSet e ∈ truncationExternalClass H) ↔
      e ∈ truncationExternalClass H := by
  simp only [truncationExternalClass, Finset.mem_filter, Finset.mem_univ, true_and]
  exact cliqueTruncationAutomorphism_crosses_iff H (ρ g) e.val

/-- Arc transitivity of the base gives transitivity on the external matching. -/
theorem lifted_external_class_transitive
    (harc : ∀ a b : H.Dart, ∃ g : Γ, dartAutomorphism H (ρ g) a = b) :
    ∀ x ∈ truncationExternalClass H, ∀ y ∈ truncationExternalClass H,
      ∃ g : Γ, (liftedTruncationRepresentation H ρ g).mapEdgeSet x = y := by
  intro x hx y hy
  rcases x with ⟨x,hxedge⟩
  rcases y with ⟨y,hyedge⟩
  induction x using Sym2.ind with
  | _ a b =>
    induction y using Sym2.ind with
    | _ c d =>
      have hx' : a.fst ≠ b.fst := by
        exact (Finset.mem_filter.mp hx).2
      have hy' : c.fst ≠ d.fst := by
        exact (Finset.mem_filter.mp hy).2
      have hb : b = a.symm := by
        rcases hxedge with ⟨h,_⟩ | h
        · exact (hx' h).elim
        · exact h
      have hd : d = c.symm := by
        rcases hyedge with ⟨h,_⟩ | h
        · exact (hy' h).elim
        · exact h
      subst b; subst d
      obtain ⟨g,hg⟩ := harc a c
      refine ⟨g,Subtype.ext ?_⟩
      change (s(a,a.symm)).map (cliqueTruncationAutomorphism H (ρ g)) = s(c,c.symm)
      change s(dartAutomorphism H (ρ g) a,dartAutomorphism H (ρ g) a.symm) = _
      rw [dartAutomorphism_symm, hg]

/-- Transitivity on unordered pairs of incident ports gives transitivity on
the internal clique edges, without assuming transitivity on ordered pairs. -/
theorem lifted_internal_class_transitive
    (hpair : ∀ a b c d : H.Dart, a.fst = b.fst → c.fst = d.fst →
      a ≠ b → c ≠ d → ∃ g : Γ,
        (s(a,b)).map (dartAutomorphism H (ρ g)) = s(c,d)) :
    ∀ x ∈ (truncationExternalClass H)ᶜ, ∀ y ∈ (truncationExternalClass H)ᶜ,
      ∃ g : Γ, (liftedTruncationRepresentation H ρ g).mapEdgeSet x = y := by
  intro x hx y hy
  rcases x with ⟨x,hxedge⟩
  rcases y with ⟨y,hyedge⟩
  induction x using Sym2.ind with
  | _ a b =>
    induction y using Sym2.ind with
    | _ c d =>
      have hx' : a.fst = b.fst := by
        have hn : ¬ crossesBlocks (fun a : H.Dart => a.fst) s(a,b) := by
          simpa only [Finset.mem_compl, truncationExternalClass, Finset.mem_filter,
            Finset.mem_univ, true_and] using hx
        exact not_not.mp hn
      have hy' : c.fst = d.fst := by
        have hn : ¬ crossesBlocks (fun a : H.Dart => a.fst) s(c,d) := by
          simpa only [Finset.mem_compl, truncationExternalClass, Finset.mem_filter,
            Finset.mem_univ, true_and] using hy
        exact not_not.mp hn
      obtain ⟨g,hg⟩ := hpair a b c d hx' hy'
        ((cliqueTruncation H).ne_of_adj hxedge) ((cliqueTruncation H).ne_of_adj hyedge)
      exact ⟨g,Subtype.ext hg⟩

#print axioms lifted_external_class_transitive
#print axioms lifted_internal_class_transitive
end GillibertFairTraversal
