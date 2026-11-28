import MinimumOddFactorGeodesicDeletion
import CubicFactorComplement

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Only the invariant minimum-cycle two-factor is supplied; its
complementary matching and all cycle witnesses are derived. -/
theorem hasGeodesicDeletion_of_invariant_minimum_two_factor
    {V : Type*} [Fintype V] [DecidableEq V]
    (G F : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
    (hG : G.Connected) (hreg : ∀ x, G.degree x = 3)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (hFG : F ≤ G) (hFdeg : ∀ x, F.degree x = 2)
    (hFinv : ∀ (φ : G ≃g G) x y, F.Adj (φ x) (φ y) ↔ F.Adj x y)
    (hodd : Odd G.girth)
    (hFmin : ∀ (a : V) (c : F.Walk a a), c.IsCycle → c.length = G.girth) :
    HasGeodesicDeletion G := by
  classical
  exact hasGeodesicDeletion_of_invariant_minimum_odd_cycle_factor G F (G \ F)
    hG (two_factor_complement_decomposition G F hFG)
    (two_factor_complement_disjoint G F) hreg hFdeg
    (cubic_two_factor_complement_degree_one G F hFG hreg hFdeg) hVT hFinv
    (two_factor_complement_invariant G F hFinv) hodd hFmin

#print axioms hasGeodesicDeletion_of_invariant_minimum_two_factor
end GillibertGeodesicDeletion
