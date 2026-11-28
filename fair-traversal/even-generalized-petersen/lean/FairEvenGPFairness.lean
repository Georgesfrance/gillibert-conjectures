import FairEvenGPSpokeSaturatedSeed
import FairEvenGPOneSpokePath

namespace GillibertFairTraversal.EvenGP
open SimpleGraph

/-- Unconditional Fair family for the actual generalized Petersen graph
with even ring length 2*m and the specified square congruence. All paths,
their edge profiles and the finite averaging group are constructed. -/
theorem fair_even_generalized_petersen
    (m k : ℕ) (hm : 2 ≤ m) (hk0 : 0<k) (hkn : k<2*m) (hodd : Odd k)
    (hsq : (k : ZMod (2*m))^2=1 ∨ (k : ZMod (2*m))^2= -1) :
    letI : NeZero (2*m) := ⟨by omega⟩
    Fair (graph m k) := by
  classical
  have : NeZero (2*m) := ⟨by omega⟩
  have hk : IsUnit (k : ZMod (2*m)) := ⟨squareUnit m k hsq,squareUnit_val m k hsq⟩
  have hkne : (k : ZMod (2*m)) ≠ 0 := inner_step_ne_zero m k hm hk0 hkn
  obtain ⟨a₀,b₀,q₀,hq₀,hlow⟩ := exists_one_spoke_hamiltonian_path_seed m k hm hk
  obtain ⟨a₁,b₁,q₁,hq₁,hhigh⟩ :=
    exists_spoke_saturated_hamiltonian_path_seed m k hm hk0 hkn hodd
  let Γ := layerAut m k
  let _ : Finite (graph m k ≃g graph m k) :=
    Finite.of_injective
      (fun φ : graph m k ≃g graph m k => (φ : (Bool × ZMod (2*m)) → (Bool × ZMod (2*m))))
      DFunLike.coe_injective
  let _ : Fintype Γ := Fintype.ofFinite Γ
  let ρ : Γ →* (graph m k ≃g graph m k) := (layerAut m k).subtype
  have hvertices : Fintype.card (Bool × ZMod (2*m))=2*(2*m) := by
    simp only [Fintype.card_prod,Fintype.card_bool,ZMod.card]
  have hcycle : (spokes m k)ᶜ.card=2*(2*m) := by
    rw [cycles_card m k hm hsq hkne]
    omega
  exact fair_of_even_gp_orbit_profiles (graph m k) ρ (spokes m k)
    (2*m) (by omega) hvertices (spokes_card m k) hcycle
    q₀ q₁ hq₀ hq₁ hlow hhigh
    (fun φ e => spokes_stable m k φ e)
    (fun x hx y hy => spokes_transitive m k x y hx hy)
    (fun x hx y hy => cycles_transitive m k hm hsq hkne x y hx hy)

#print axioms fair_even_generalized_petersen
end GillibertFairTraversal.EvenGP
