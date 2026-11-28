import FairOddGPCRTGlobalSpokeCounts
import FairOddGPCRTEdgeClasses
import FairGeneralizedPetersenOneSpokePath
import FairGeneralizedPetersenCRT
import FairGraphIsoTransport
import FairOddCRTOrbitAssembly

/-! SOURCE ONLY until all action/class/LOW/transport modules and this
final assembly are checked. The final closure statement supplies no HP,
profile, action, or Fair premise: both paths and all counts are derived. -/
namespace GillibertFairTraversal.OddGPCRT
open SimpleGraph
noncomputable section

theorem mem_spokes_iff_predicate (r s : ℕ) [NeZero r] [NeZero s]
    (e : (graph r s).edgeSet) : e ∈ spokes r s ↔ spokePredicate Prod.fst e.val := by
  rw [spokes_eq_filter]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,spokePredicate]

theorem seed_spoke_count_eq_raw (r s : ℕ) [NeZero r] [NeZero s]
    {a b : Vertex r s} (p : (graph r s).Walk a b) :
    ((walkSeedEdges (graph r s) p) ∩ spokes r s).card=
      (p.edges.toFinset.filter (spokePredicate Prod.fst)).card := by
  classical
  apply Finset.card_bij (fun e _ => e.val)
  · intro e he
    obtain ⟨hw,hs⟩ := Finset.mem_inter.mp he
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ?_,?_⟩
    · simpa only [walkSeedEdges,Finset.mem_filter,Finset.mem_univ,true_and] using hw
    · exact (mem_spokes_iff_predicate r s e).mp hs
  · intro e he f hf h
    exact Subtype.ext h
  · intro e he
    obtain ⟨hm,hP⟩ := Finset.mem_filter.mp he
    have hmem := List.mem_toFinset.mp hm
    let f : (graph r s).edgeSet := ⟨e,p.edges_subset_edgeSet hmem⟩
    refine ⟨f,Finset.mem_inter.mpr ⟨?_,?_⟩,rfl⟩
    · simpa only [walkSeedEdges,Finset.mem_filter,Finset.mem_univ,true_and] using hmem
    · exact (mem_spokes_iff_predicate r s f).mpr hP

theorem crt_spoke_predicate_map (r s k : ℕ) (hcop : r.Coprime s)
    (hk : ZMod.chineseRemainder hcop (k : ZMod (r*s))=(1,-1))
    (e : Sym2 (Bool × ZMod (r*s))) :
    spokePredicate Prod.fst (e.map (GeneralizedPetersen.crtGraphIso r s k hcop hk)) ↔
      e.map Prod.fst=s(false,true) := by
  have hproj : (e.map (GeneralizedPetersen.crtGraphIso r s k hcop hk)).map Prod.fst=
      e.map Prod.fst := by
    induction e using Sym2.ind with
    | _ x y => rfl
  change (e.map (GeneralizedPetersen.crtGraphIso r s k hcop hk)).map Prod.fst=
      s(false,true) ↔ e.map Prod.fst=s(false,true)
  rw [hproj]

theorem crt_step_isUnit (r s k : ℕ) (hcop : r.Coprime s)
    (hk : ZMod.chineseRemainder hcop (k : ZMod (r*s))=(1,-1)) :
    IsUnit (k : ZMod (r*s)) := by
  have hsq : (k : ZMod (r*s))*(k : ZMod (r*s))=1 := by
    apply (ZMod.chineseRemainder hcop).injective
    simpa only [map_mul,map_one,hk] using
      (show ((1,-1) : ZMod r × ZMod s)*(1,-1)=1 by ext <;> simp)
  exact ⟨⟨(k : ZMod (r*s)),(k : ZMod (r*s)),hsq,hsq⟩,rfl⟩

theorem exists_actual_crt_low (q s k : ℕ) (hs0 : 0 < s)
    (hcop : (2*q+3).Coprime s)
    (hk : ZMod.chineseRemainder hcop (k : ZMod ((2*q+3)*s))=(1,-1)) :
    ∃ (a b : Vertex (2*q+3) s) (p : (graph (2*q+3) s).Walk a b),p.IsHamiltonian ∧
      (p.edges.toFinset.filter (spokePredicate Prod.fst)).card=1 := by
  classical
  have hn : 3 ≤ (2*q+3)*s := by nlinarith [Nat.zero_le (q*s)]
  obtain ⟨a,b,p,hp,hraw⟩ := GeneralizedPetersen.exists_one_spoke_hamiltonian_path
    ((2*q+3)*s) k hn (crt_step_isUnit (2*q+3) s k hcop hk)
  let φ := GeneralizedPetersen.crtGraphIso (2*q+3) s k hcop hk
  refine ⟨φ a,φ b,p.map φ.toHom,hp.map φ.toHom φ.bijective,?_⟩
  have hm := iso_mapped_walk_filtered_count φ p (spokePredicate Prod.fst)
  have hfilters : (p.edges.toFinset.filter fun e => spokePredicate Prod.fst (e.map φ))=
      (p.edges.toFinset.filter fun e => e.map Prod.fst=s(false,true)) := by
    apply Finset.filter_congr
    intro e _
    exact crt_spoke_predicate_map (2*q+3) s k hcop hk e
  rw [hfilters,hraw] at hm
  exact hm

/-- Final CRT-parameter theorem: actual HIGH, transported actual LOW,
actual finite automorphism action and actual orbit classes are derived. -/
theorem fair_odd_crt_of_coprime_parameters (q s k : ℕ)
    (hs0 : 0 < s) (hs : Odd s) (hcop : (2*q+3).Coprime s)
    (hk : ZMod.chineseRemainder hcop (k : ZMod ((2*q+3)*s))=(1,-1)) :
    letI : NeZero (2*q+3) := ⟨by omega⟩
    letI : NeZero s := ⟨by omega⟩
    Fair (graph (2*q+3) s) := by
  classical
  have : NeZero (2*q+3) := ⟨by omega⟩
  have : NeZero s := ⟨by omega⟩
  let Γ := layerAut (2*q+3) s
  let _ : Finite (graph (2*q+3) s ≃g graph (2*q+3) s) :=
    Finite.of_injective
      (fun φ : graph (2*q+3) s ≃g graph (2*q+3) s =>
        (φ : Vertex (2*q+3) s → Vertex (2*q+3) s)) DFunLike.coe_injective
  let _ : Fintype Γ := Fintype.ofFinite Γ
  let ρ : Γ →* (graph (2*q+3) s ≃g graph (2*q+3) s) :=
    (layerAut (2*q+3) s).subtype
  obtain ⟨a₀,b₀,p₀,hp₀,hraw₀⟩ := exists_actual_crt_low q s k hs0 hcop hk
  have hro : Odd (2*q+3) := ⟨q+1,by omega⟩
  obtain ⟨a₁,b₁,p₁,hp₁,hraw₁⟩ := exists_actual_odd_crt_high
    (2*q+3) s (by omega) hro hs0 hs
  have hvertices : Fintype.card (Vertex (2*q+3) s)=2*((2*q+3)*s) := by
    simp only [Vertex,Coord,Fintype.card_prod,Fintype.card_bool,ZMod.card]
  have hlow : ((walkSeedEdges (graph (2*q+3) s) p₀)∩spokes (2*q+3) s).card=1 := by
    rw [seed_spoke_count_eq_raw,hraw₀]
  have hhigh : ((walkSeedEdges (graph (2*q+3) s) p₁)∩spokes (2*q+3) s).card=(2*q+2)*s := by
    calc
      _ = (p₁.edges.toFinset.filter (spokePredicate Prod.fst)).card :=
        seed_spoke_count_eq_raw _ _ _
      _ = (2*q+3-1)*s := hraw₁
      _ = (2*q+2)*s := by rw [show 2*q+3-1=2*q+2 by omega]
  apply fair_of_odd_crt_orbit_profiles (graph (2*q+3) s) ρ (spokes (2*q+3) s)
    q s hs0 hvertices (spokes_card _ _)
    (by simpa only [Nat.mul_assoc] using cycles_card (2*q+3) s (by omega))
    p₀ p₁ hp₀ hp₁ hlow hhigh
  · intro φ e
    exact spokes_stable (2*q+3) s φ e
  · intro x hx y hy
    exact spokes_transitive (2*q+3) s x y hx hy
  · intro x hx y hy
    exact cycles_transitive (2*q+3) s (by omega) x y hx hy

/-- The same actual Fair family transported back to the exact GP graph.
No HP, profile, action, or Fair property is a premise of this corollary. -/
theorem fair_generalized_petersen_of_odd_crt (q s k : ℕ)
    (hs0 : 0 < s) (hs : Odd s) (hcop : (2*q+3).Coprime s)
    (hk : ZMod.chineseRemainder hcop (k : ZMod ((2*q+3)*s))=(1,-1)) :
    letI : NeZero (2*q+3) := ⟨by omega⟩
    letI : NeZero s := ⟨by omega⟩
    Fair (GeneralizedPetersen.graph ((2*q+3)*s) k) := by
  classical
  have : NeZero (2*q+3) := ⟨by omega⟩
  have : NeZero s := ⟨by omega⟩
  apply fair_of_graphIso (GeneralizedPetersen.crtGraphIso (2*q+3) s k hcop hk).symm
  exact fair_odd_crt_of_coprime_parameters q s k hs0 hs hcop hk

#print axioms seed_spoke_count_eq_raw
#print axioms crt_step_isUnit
#print axioms exists_actual_crt_low
#print axioms fair_odd_crt_of_coprime_parameters
#print axioms fair_generalized_petersen_of_odd_crt
end
end GillibertFairTraversal.OddGPCRT
