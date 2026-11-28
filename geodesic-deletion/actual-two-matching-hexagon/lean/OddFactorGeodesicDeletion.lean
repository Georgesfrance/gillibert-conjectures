import OddFactorLocalAssembly
import InvariantOddFactorMixedBypass
import CycleMixedOrbitSupply
import MixedCycleExistence

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Full geodesic deletion for an invariant odd cycle factor once its
FF pairs lie on ordinary minimum cycles. Mixed-cycle existence and
supply at every MF pair are derived inside the proof. -/
theorem hasGeodesicDeletion_of_invariant_odd_factor_minimum_cycles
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
    (hFodd : ∀ (a : V) (c : F.Walk a a), c.IsCycle → Odd c.length)
    {w : V} (d : F.Walk w w) (hd : d.IsCycle)
    (hFF : ∀ u s t, F.Adj u s → F.Adj u t → s ≠ t →
      ∃ (hus : G.Adj u s) (hut : G.Adj u t) (r : ℕ) (q : G.Walk s t),
        ((q.cons hus).concat hut.symm).IsCycle ∧
        ((q.cons hus).concat hut.symm).length = 2*r+1 ∧
        ((q.cons hus).concat hut.symm).length = G.girth) :
    HasGeodesicDeletion G := by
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
  have hunique : ∀ x y z, M.Adj x y → M.Adj x z → y = z := by
    intro x y z hxy hxz
    obtain ⟨m,_,hm⟩ := degree_eq_one_iff_existsUnique_adj.mp (hMdeg x)
    exact (hm y hxy).trans (hm z hxz).symm
  obtain ⟨h,a,c,hc,hmixed,hlen,hminimum⟩ := exists_minimum_cycle_using_matching
    G F M hFG hMG (fun x y hF hM => hdis x y hM hF) hFneigh hMneigh
  apply hasGeodesicDeletion_of_odd_factor_local_bypasses G F M hG
    (by intro x; rw [hreg x]; omega) hdecomp hunique hFF
  intro u v p hp s t hsout htout hMs hFt
  have hus : G.Adj u s := hMG hMs
  have hut : G.Adj u t := hFG hFt
  obtain ⟨q,hq,hqlen⟩ := invariant_odd_factor_cycle_supplies_source_pair
    G F M hdecomp hFdeg hMdeg hVT hFinv hMinv hdis d hd (hFodd w d hd)
      u s t hus hut hMs hFt c hc hmixed
  exact invariant_odd_factor_mixed_pair_geodesic_bypass G F M hdecomp hdis hreg
    hFdeg hMdeg hVT hFinv hMinv h hminimum hFodd d hd
    p hp hus hut hMs hFt hsout htout q hq (hqlen.trans hlen)

#print axioms hasGeodesicDeletion_of_invariant_odd_factor_minimum_cycles
end GillibertGeodesicDeletion
