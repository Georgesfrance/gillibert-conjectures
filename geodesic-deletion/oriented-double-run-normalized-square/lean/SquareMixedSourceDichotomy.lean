import SquareCompleteOrbitBypass
import CycleMixedOrbitSupply
import MixedCycleExistence

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Source supply and both nonmutual orbit cases are derived internally.
Only an equivariant mutual selection can remain instead of a bypass. -/
theorem minimum_bad_square_mixed_source_bypass_or_mutual
    {V : Type*} [Fintype V] [DecidableEq V]
    (G F M : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel F.Adj] [DecidableRel M.Adj]
    (hG : G.Connected) (hdecomp : G = F ⊔ M)
    (hdis : ∀ x y, M.Adj x y → ¬ F.Adj x y)
    (hreg : ∀ x, G.degree x = 3) (hFdeg : ∀ x, F.degree x = 2)
    (hMdeg : ∀ x, M.degree x = 1)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (hFinv : ∀ (φ : G ≃g G) x y, F.Adj (φ x) (φ y) ↔ F.Adj x y)
    (hMinv : ∀ (φ : G ≃g G) x y, M.Adj (φ x) (φ y) ↔ M.Adj x y)
    (hg : 4 ≤ G.girth)
    (hFmin : ∀ (x : V) (c : F.Walk x x), c.IsCycle → c.length = 4)
    {u v s t : V} (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hMs : M.Adj u s) (hFt : F.Adj u t)
    (hsout : s ∉ p.support) (htout : t ∉ p.support)
    (hmin : ∀ {x y} (r : G.Walk x y), r.length = G.dist x y → r.length < p.length →
      (G.induce {z | z ∉ r.support}).Connected)
    (hbad : ¬ (G.induce {z | z ∉ p.support}).Connected) :
    (G.induce {z | z ∉ p.support}).Reachable ⟨s,hsout⟩ ⟨t,htout⟩ ∨
      ∃ f : V → V, (∀ x, F.Adj x (f x)) ∧
        (∀ (φ : G ≃g G) x, f (φ x) = φ (f x)) ∧ f (f u) = u ∧ f u = t := by
  classical
  let : Nonempty V := hG.nonempty
  have hFG : F ≤ G := by intro x y hxy; rw [hdecomp]; exact Or.inl hxy
  have hMG : M ≤ G := by intro x y hxy; rw [hdecomp]; exact Or.inr hxy
  have hFneigh : ∀ x, ∃ y, F.Adj x y := by
    intro x
    have hh : 0 < (F.neighborFinset x).card := by simp [hFdeg]
    obtain ⟨y,hy⟩ := Finset.card_pos.mp hh
    exact ⟨y,(F.mem_neighborFinset x y).mp hy⟩
  have hMneigh : ∀ x, ∃ y, M.Adj x y := by
    intro x
    obtain ⟨y,hy,_⟩ := degree_eq_one_iff_existsUnique_adj.mp (hMdeg x)
    exact ⟨y,hy⟩
  obtain ⟨h,w,c,hc,hmixed,hlen,hminimum⟩ := exists_minimum_cycle_using_matching
    G F M hFG hMG (fun x y hF hM => hdis x y hM hF) hFneigh hMneigh
  have hus := hMG hMs
  have hut := hFG hFt
  rcases neighbour_orbit_complete_or_equivariant_selection G F hVT hFdeg hFinv u t hFt
    with hcomplete | ⟨f,hf,horbit,heq,hbij⟩
  · left
    obtain ⟨q,hq,hqlen⟩ := cycle_using_matching_supplies_complete_source_pair
      G F M hdecomp hMdeg hMinv hdis u s t hus hut hMs hFt hcomplete c hc hmixed
    exact complete_orbit_square_mixed_bypass G F M hG hdecomp hdis hreg hFdeg hMdeg
      hVT hFinv hMinv hg hFmin h hminimum p hp hus hut hMs hFt hcomplete hsout htout
      q hq (hqlen.trans hlen) hmin hbad
  · by_cases hmut : f (f u) = u
    · right
      refine ⟨f,hf,heq,hmut,?_⟩
      exact ((horbit u t).mp ⟨1,rfl,rfl⟩).symm
    · left
      have hnonmut : ∀ x, f (f x) ≠ x := by
        intro x hh
        obtain ⟨φ,hφ⟩ := hVT u x
        apply hmut
        apply φ.injective
        simpa only [← hφ,heq φ u,heq φ (f u)] using hh
      have hedge := degree_two_nonmutual_selection_orients_edges F hFdeg f hf hbij hnonmut
      let σ : Equiv.Perm V := Equiv.ofBijective f hbij
      have hpred (x y : V) : x = f y ↔ y = σ.symm x := by
        constructor
        · intro he
          apply σ.injective
          change f y = σ (σ.symm x)
          simpa only [σ.apply_symm_apply] using he.symm
        · intro he
          change x = σ y
          rw [he,σ.apply_symm_apply]
      have horient : ∀ x y, F.Adj x y ↔ y = σ x ∨ y = σ.symm x := by
        intro x y
        exact (hedge x y).trans (or_congr Iff.rfl (hpred x y))
      have hne : ∀ x, σ x ≠ σ.symm x := by
        intro x he
        apply hnonmut x
        change σ (σ x) = x
        simpa only [σ.apply_symm_apply] using congrArg σ he
      obtain ⟨q,hq,hqlen⟩ := cycle_using_matching_supplies_oriented_source_pair
        G F M hdecomp hMdeg hMinv hdis σ horient hne u s t hus hut hMs hFt horbit c hc hmixed
      exact oriented_square_mixed_bypass G F M hG hdecomp hdis hreg hFdeg hMdeg
        hVT hFinv hMinv hg hFmin σ horient hne h hminimum p hp hus hut hMs hFt horbit
        hsout htout q hq (hqlen.trans hlen) hmin hbad

#print axioms minimum_bad_square_mixed_source_bypass_or_mutual
end GillibertGeodesicDeletion
