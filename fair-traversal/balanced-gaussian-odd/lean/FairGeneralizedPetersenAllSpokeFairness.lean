import FairGeneralizedPetersenSquareEdgeClasses
import FairGeneralizedPetersenOneSpokePath
import FairEvenGPOrbitAssembly

/-! SOURCE ONLY, NOT CHECKED. This conditional assembly requires an actual
Hamiltonian HIGH containing the actual spokes. It does not supply that path.
The generic graph and its action have no parity hypothesis. -/
namespace GillibertFairTraversal.GeneralizedPetersen.SquareActions
open SimpleGraph

theorem mem_spokes_iff_projection (n k : ℕ) [NeZero n]
    (e : (graph n k).edgeSet) :
    e ∈ spokes n k ↔ e.val.map Prod.fst=s(false,true) := by
  rw [spokes_eq_filter]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]

theorem walkSeed_spoke_count_eq_projection (n k : ℕ) [NeZero n]
    {a b : Bool × ZMod n} (q : (graph n k).Walk a b) :
    ((walkSeedEdges (graph n k) q) ∩ spokes n k).card=
      (q.edges.toFinset.filter fun e => e.map Prod.fst=s(false,true)).card := by
  classical
  apply Finset.card_bij (fun e _ => e.val)
  · intro e he
    obtain ⟨hs,ht⟩ := Finset.mem_inter.mp he
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ?_,?_⟩
    · simpa only [walkSeedEdges,Finset.mem_filter,Finset.mem_univ,true_and] using hs
    · exact (mem_spokes_iff_projection n k e).mp ht
  · intro e he f hf h
    exact Subtype.ext h
  · intro e he
    obtain ⟨hm,hproj⟩ := Finset.mem_filter.mp he
    have hmem := List.mem_toFinset.mp hm
    let f : (graph n k).edgeSet := ⟨e,q.edges_subset_edgeSet hmem⟩
    refine ⟨f,Finset.mem_inter.mpr ⟨?_,?_⟩,rfl⟩
    · simpa only [walkSeedEdges,Finset.mem_filter,Finset.mem_univ,true_and] using hmem
    · exact (mem_spokes_iff_projection n k f).mpr hproj

/-- The HIGH is a real walk with all spokes, not a numerical profile. -/
theorem fair_of_actual_all_spoke_high (n k : ℕ) [NeZero n] (hn : 4 ≤ n)
    (hsq : (k : ZMod n)^2=1 ∨ (k : ZMod n)^2= -1)
    {a b : Bool × ZMod n} (p : (graph n k).Walk a b)
    (hp : p.IsHamiltonian)
    (hsp : ∀ z : ZMod n,s((false,z),(true,z)) ∈ p.edges) :
    Fair (graph n k) := by
  classical
  have hn3 : 3 ≤ n := by omega
  have hk : IsUnit (k : ZMod n) := ⟨squareUnit n k hsq,squareUnit_val n k hsq⟩
  have hkne : (k : ZMod n) ≠ 0 := by
    intro hzero
    have hh : (k : ZMod n)*0=(k : ZMod n)*1 := by rw [hzero]; simp
    have h01 := scale_injective n k hsq hh
    exact CyclicVoltage.cyclic_one_ne_zero n hn3 h01.symm
  obtain ⟨a₀,b₀,q₀,hq₀,hraw⟩ :=
    GeneralizedPetersen.exists_one_spoke_hamiltonian_path n k hn3 hk
  have hlow : ((walkSeedEdges (graph n k) q₀) ∩ spokes n k).card=1 := by
    rw [walkSeed_spoke_count_eq_projection]
    exact hraw
  have hhigh : ((walkSeedEdges (graph n k) p) ∩ spokes n k).card=n := by
    calc
      _ = (spokes n k).card := seed_inter_card_of_containment (graph n k) p
        (spokes n k) (by
          intro e he
          obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp he
          exact hsp z)
      _ = n := spokes_card n k
  let Γ := layerAut n k
  let _ : Finite (graph n k ≃g graph n k) :=
    Finite.of_injective
      (fun φ : graph n k ≃g graph n k => (φ : (Bool × ZMod n) → (Bool × ZMod n)))
      DFunLike.coe_injective
  let _ : Fintype Γ := Fintype.ofFinite Γ
  let ρ : Γ →* (graph n k ≃g graph n k) := (layerAut n k).subtype
  have hvertices : Fintype.card (Bool × ZMod n)=2*n := by
    simp only [Fintype.card_prod,Fintype.card_bool,ZMod.card]
  exact fair_of_even_gp_orbit_profiles (graph n k) ρ (spokes n k)
    n hn hvertices (spokes_card n k) (cycles_card n k hn3 hsq hkne)
    q₀ p hq₀ hp hlow hhigh
    (fun φ e => spokes_stable n k φ e)
    (fun x hx y hy => spokes_transitive n k x y hx hy)
    (fun x hx y hy => cycles_transitive n k hn3 hsq hkne x y hx hy)

#print axioms walkSeed_spoke_count_eq_projection
#print axioms fair_of_actual_all_spoke_high
end GillibertFairTraversal.GeneralizedPetersen.SquareActions
