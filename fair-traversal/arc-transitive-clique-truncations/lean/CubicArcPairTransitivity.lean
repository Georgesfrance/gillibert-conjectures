import CliqueTruncationAutomorphisms
import TriangleTruncationInstantiation

namespace GillibertFairTraversal
open SimpleGraph

private theorem third_of_card_three {A : Type*} [DecidableEq A]
    (T : Finset A) (hT : T.card = 3) (a b : A)
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) :
    ∃ e ∈ T, e ≠ a ∧ e ≠ b ∧ ∀ x ∈ T, x=a ∨ x=b ∨ x=e := by
  have hex : ∃ e ∈ T, e ≠ a ∧ e ≠ b := by
    by_contra h
    push Not at h
    have hsub : T ⊆ {a,b} := by
      intro x hx
      by_cases he : x=a
      · simp [he]
      · simp [h x hx he]
    have hc := Finset.card_le_card hsub
    have hp : ({a,b} : Finset A).card = 2 := by simp [hab]
    omega
  obtain ⟨e,he,hea,heb⟩ := hex
  have hsub : ({a,b,e} : Finset A) ⊆ T := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({a,b,e} : Finset A).card = 3 := by simp [hab,hea.symm,heb.symm]
  have heq : ({a,b,e} : Finset A) = T :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨e,he,hea,heb,?_⟩
  intro x hx
  rw [← heq] at hx
  simpa only [Finset.mem_insert,Finset.mem_singleton] using hx

/-- For cubic graphs arc transitivity already implies transitivity on
unordered pairs of incident ports: map the unique third port instead. -/
theorem cubic_arc_transitive_unordered_port_pairs
    {V Γ : Type} [Fintype V] [DecidableEq V] [Group Γ]
    (H : SimpleGraph V) [DecidableRel H.Adj] (ρ : Γ →* (H ≃g H))
    (hreg : ∀ v, H.degree v = 3)
    (harc : ∀ a b : H.Dart, ∃ g : Γ, dartAutomorphism H (ρ g) a = b) :
    ∀ a b c d : H.Dart, a.fst = b.fst → c.fst = d.fst →
      a ≠ b → c ≠ d → ∃ g : Γ,
        (s(a,b)).map (dartAutomorphism H (ρ g)) = s(c,d) := by
  classical
  intro a b c d habf hcdf hab hcd
  let T (v : V) := Finset.univ.filter (fun x : H.Dart => x.fst = v)
  obtain ⟨e,he,hea,heb,_⟩ := third_of_card_three (T a.fst)
    (TriangleTraceability.cubic_dart_fiber_card H hreg a.fst) a b
    (by simp [T]) (by simp [T,habf]) hab
  obtain ⟨f,hf,hfc,hfd,hcover⟩ := third_of_card_three (T c.fst)
    (TriangleTraceability.cubic_dart_fiber_card H hreg c.fst) c d
    (by simp [T]) (by simp [T,hcdf]) hcd
  have hef : e.fst = a.fst := (Finset.mem_filter.mp he).2
  have hff : f.fst = c.fst := (Finset.mem_filter.mp hf).2
  obtain ⟨g,hg⟩ := harc e f
  let π := dartAutomorphism H (ρ g)
  have hbase : (ρ g) a.fst = c.fst := by
    have hh := congrArg (fun x : H.Dart => x.fst) hg
    change (ρ g) e.fst = f.fst at hh
    simpa only [hef,hff] using hh
  have haT : π a ∈ T c.fst := by
    simp only [T,Finset.mem_filter,Finset.mem_univ,true_and]
    exact hbase
  have hbT : π b ∈ T c.fst := by
    simp only [T,Finset.mem_filter,Finset.mem_univ,true_and]
    change (ρ g) b.fst = c.fst
    simpa only [habf] using hbase
  have haf : π a ≠ f := by
    intro h
    exact hea (π.injective (h.trans hg.symm)).symm
  have hbf : π b ≠ f := by
    intro h
    exact heb (π.injective (h.trans hg.symm)).symm
  have ha' : π a = c ∨ π a = d := by
    rcases hcover (π a) haT with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (haf h).elim
  have hb' : π b = c ∨ π b = d := by
    rcases hcover (π b) hbT with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hbf h).elim
  have hn : π a ≠ π b := π.injective.ne hab
  refine ⟨g,?_⟩
  change s(π a,π b) = s(c,d)
  rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb'
  · exact (hn (ha'.trans hb'.symm)).elim
  · rw [ha',hb']
  · rw [ha',hb']; exact Sym2.eq_swap
  · exact (hn (ha'.trans hb'.symm)).elim

#print axioms cubic_arc_transitive_unordered_port_pairs
end GillibertFairTraversal
