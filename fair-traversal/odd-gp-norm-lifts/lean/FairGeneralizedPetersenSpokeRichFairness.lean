import FairGeneralizedPetersenAllSpokeFairness

namespace GillibertFairTraversal.GeneralizedPetersen.SquareActions
open SimpleGraph

private theorem spoke_balance {n s c d : ℕ} (hn : 4 ≤ n)
    (hs : 2*n ≤ 3*s) (hc : 1+c = 2*n-1) (hd : s+d = 2*n-1) :
    2*n*((3*s-(2*n-1))*1+(2*n-4)*s) =
      n*((3*s-(2*n-1))*c+(2*n-4)*d) := by
  let x := 3*s-(2*n-1)
  let y := 2*n-4
  have hx : x+2*n = 3*s+1 := by dsimp [x]; omega
  have hy : y+4 = 2*n := by dsimp [y]; omega
  have hlow : c+2 = 2*n := by omega
  have hhigh : s+d+1 = 2*n := by omega
  change 2*n*(x*1+y*s) = n*(x*c+y*d)
  zify at hx hy hlow hhigh ⊢
  have hx' : (x : ℤ) = 3*s+1-2*n := by linarith
  have hy' : (y : ℤ) = 2*n-4 := by linarith
  have hc' : (c : ℤ) = 2*n-2 := by linarith
  have hd' : (d : ℤ) = 2*n-1-s := by linarith
  rw [hx',hy',hc',hd']
  ring

/-- A single actual Hamilton path with at least 2n/3 spokes supplies
the high path; the one-spoke path and the group averages are constructed. -/
theorem fair_of_actual_spoke_rich_path (n k : ℕ) [NeZero n] (hn : 4 ≤ n)
    (hsq : (k : ZMod n)^2=1 ∨ (k : ZMod n)^2= -1)
    {a b : Bool × ZMod n} (p : (graph n k).Walk a b) (hp : p.IsHamiltonian)
    (hcount : 2*n ≤ 3*(p.edges.toFinset.filter fun e => e.map Prod.fst=s(false,true)).card) :
    Fair (graph n k) := by
  classical
  have hn3 : 3 ≤ n := by omega
  have hk : IsUnit (k : ZMod n) := ⟨squareUnit n k hsq,squareUnit_val n k hsq⟩
  have hkne : (k : ZMod n) ≠ 0 := by
    intro hzero
    have hh : (k : ZMod n)*0=(k : ZMod n)*1 := by rw [hzero]; simp
    exact CyclicVoltage.cyclic_one_ne_zero n hn3 (scale_injective n k hsq hh).symm
  obtain ⟨a₀,b₀,q,hq,hraw⟩ := exists_one_spoke_hamiltonian_path n k hn3 hk
  let F := spokes n k
  let S := walkSeedEdges (graph n k) p
  let Q := walkSeedEdges (graph n k) q
  have hlow : (Q ∩ F).card=1 :=
    (walkSeed_spoke_count_eq_projection n k q).trans hraw
  have hhigh : 2*n ≤ 3*(S ∩ F).card := by
    simpa only [S,F,walkSeed_spoke_count_eq_projection] using hcount
  have vertices : Fintype.card (Bool × ZMod n) = 2*n := by
    simp only [Fintype.card_prod,Fintype.card_bool,ZMod.card]
  have rowQ : Q.card = 2*n-1 := (hamiltonian_walkSeedEdges_card _ q hq).trans (by rw [vertices])
  have rowS : S.card = 2*n-1 := (hamiltonian_walkSeedEdges_card _ p hp).trans (by rw [vertices])
  have hc := seed_complement_profile Q F
  have hd := seed_complement_profile S F
  rw [hlow,rowQ] at hc
  rw [rowS] at hd
  let Γ := layerAut n k
  let _ : Finite (graph n k ≃g graph n k) := Finite.of_injective
    (fun φ : graph n k ≃g graph n k => (φ : (Bool × ZMod n) → (Bool × ZMod n)))
    DFunLike.coe_injective
  let _ : Fintype Γ := Fintype.ofFinite Γ
  let ρ : Γ →* (graph n k ≃g graph n k) := (layerAut n k).subtype
  have fcard : F.card=n := spokes_card n k
  have ccard : Fᶜ.card=2*n := cycles_card n k hn3 hsq hkne
  apply fair_of_balanced_two_weighted_orbit_paths (graph n k) ρ F q p hq hp
    (3*(S ∩ F).card-(2*n-1)) (2*n-4) (by omega)
    (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
    (Finset.card_pos.mp (show 0 < Q.card by omega))
    (fun φ e => spokes_stable n k φ e)
    (fun x hx y hy => spokes_transitive n k x y hx hy)
    (fun x hx y hy => cycles_transitive n k hn3 hsq hkne x y hx hy)
  change Fᶜ.card * ((3*(S ∩ F).card-(2*n-1))*(Q ∩ F).card+(2*n-4)*(S ∩ F).card) =
    F.card * ((3*(S ∩ F).card-(2*n-1))*(Q ∩ Fᶜ).card+(2*n-4)*(S ∩ Fᶜ).card)
  rw [ccard,fcard,hlow]
  exact spoke_balance hn hhigh hc hd

#print axioms fair_of_actual_spoke_rich_path
end GillibertFairTraversal.GeneralizedPetersen.SquareActions
