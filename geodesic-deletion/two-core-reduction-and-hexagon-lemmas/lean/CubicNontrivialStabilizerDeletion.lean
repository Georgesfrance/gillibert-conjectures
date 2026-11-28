import CubicEvenNontrivialStabilizerDeletion
import CubicOddGirthGeodesicDeletion

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Every finite connected cubic vertex-transitive graph with a nontrivial
vertex stabilizer has geodesic deletion. No girth hypothesis is supplied. -/
theorem hasGeodesicDeletion_of_cubic_nontrivial_vertex_stabilizer
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hreg : ∀ x, G.degree x=3)
    (hVT : ∀ x y, ∃ τ : G ≃g G, τ x=y)
    (φ : G ≃g G) (v0 w0 : V) (hv : φ v0=v0) (hw : φ w0≠w0) :
    HasGeodesicDeletion G := by
  classical
  have hne : v0≠w0 := by
    intro he
    exact hw (by simpa only [← he] using hv)
  let : Nontrivial V := ⟨⟨v0,w0,hne⟩⟩
  have hacyc : ¬ G.IsAcyclic := by
    intro ha
    have htree : G.IsTree := ⟨hG,ha⟩
    obtain ⟨x,hx⟩ := htree.exists_vert_degree_one_of_nontrivial
    have hthree := hreg x
    omega
  obtain ⟨u,C,hC,hCl⟩ := G.exists_girth_eq_length.mpr hacyc
  have hminthree : 3≤G.girth := by
    have hh := hC.three_le_length
    omega
  intro x y p hpath hp
  rcases Nat.even_or_odd G.girth with heven | hodd
  · obtain ⟨r,hr⟩ := heven
    have hg : G.girth=2*r := by omega
    exact hasGeodesicDeletion_of_cubic_even_girth_nontrivial_stabilizer
      G hG hreg hVT r (by omega) hg φ v0 w0 hv hw p hpath hp
  · exact hasGeodesicDeletion_of_cubic_vertex_transitive_odd_girth
      G hG hreg hVT hodd p hpath hp

#print axioms hasGeodesicDeletion_of_cubic_nontrivial_vertex_stabilizer
end GillibertGeodesicDeletion
