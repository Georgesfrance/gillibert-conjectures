import OddFactorGeodesicDeletion
import TwoRegularCycleSupply

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- An invariant two-factor consisting of ordinary minimum odd cycles
and its complementary matching suffice for complete geodesic deletion.
All local cycle existence and supply obligations are derived. -/
theorem hasGeodesicDeletion_of_invariant_minimum_odd_cycle_factor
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
    (hodd : Odd G.girth)
    (hFmin : ∀ (a : V) (c : F.Walk a a), c.IsCycle → c.length = G.girth) :
    HasGeodesicDeletion G := by
  classical
  obtain ⟨w⟩ := hG.nonempty
  obtain ⟨d,hd⟩ := exists_cycle_at_of_degree_two F hFdeg w
  have hFodd : ∀ (a : V) (c : F.Walk a a), c.IsCycle → Odd c.length := by
    intro a c hc
    rw [hFmin a c hc]
    exact hodd
  apply hasGeodesicDeletion_of_invariant_odd_factor_minimum_cycles G F M hG
    hdecomp hdis hreg hFdeg hMdeg hVT hFinv hMinv hFodd d hd
  intro u s t hs ht hst
  have hFG : F ≤ G := by intro x y hxy; rw [hdecomp]; exact Or.inl hxy
  let φ : F →g G := { toFun := id, map_rel' := by intro x y hxy; exact hFG hxy }
  have hφ : Function.Injective φ := fun _ _ h => h
  obtain ⟨q,hq⟩ := degree_two_cycle_through_neighbour_pair F hFdeg u s t hs ht hst
  have hm : (((q.cons hs).concat ht.symm).map φ).IsCycle := hq.map hφ
  have hlen := hFmin u ((q.cons hs).concat ht.symm) hq
  obtain ⟨r,hr⟩ := hodd
  refine ⟨hFG hs,hFG ht,r,q.map φ,?_,?_,?_⟩
  · simpa [φ,Walk.concat_eq_append] using hm
  · simp only [Walk.length_concat,Walk.length_cons,Walk.length_map] at hlen ⊢
    omega
  · simpa only [Walk.length_concat,Walk.length_cons,Walk.length_map] using hlen

#print axioms hasGeodesicDeletion_of_invariant_minimum_odd_cycle_factor
end GillibertGeodesicDeletion
