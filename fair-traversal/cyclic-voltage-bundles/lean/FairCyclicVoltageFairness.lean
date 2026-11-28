import FairCyclicVoltageFairFamilies
import FairCyclicVoltageHighExternalCounts
import FairCyclicVoltageHighVerticalCounts
import FairHamiltonianEndpointCounts
import FairCyclicBundleBalance

/-! SOURCE ONLY: not Lean-verified until all actual HIGH count modules and
this assembly pass a clean check. The final theorem assumes only an actual
finite regular Fair base and an antisymmetric voltage, never seed profiles
or desired coverage identities. All family members are mapped actual
LOW/HIGH Hamiltonian walks. No sorry, custom axiom or native_decide. -/
namespace GillibertFairTraversal.CyclicVoltage
open SimpleGraph
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj]
variable (p : ℕ) [NeZero p] (hp : 3 ≤ p)
variable (α : V → V → ZMod p)
variable (hα : ∀ u v, H.Adj u v → α v u = -α u v)

theorem highFamilySeed_external_coverage
    (hn : 2 ≤ Fintype.card V) {r k : ℕ} (a b : Fin r → V)
    (P : ∀ i,H.Walk (a i) (b i)) (hP : ∀ i,(P i).IsHamiltonian)
    (hcover : ∀ c ∈ H.edgeSet,
      (Finset.univ.filter fun i => c ∈ (P i).edges).card=k)
    (c : H.edgeSet) (e : (bundle H p α hα).edgeSet)
    (he : e ∈ externalEdgeClass H p α hα c) :
    (∑ j : Fin r × Bool,rotatedWalkCoverage H p α hα
      (highFamilySeed H p hp α hα hn a b P hP j).2.2 e)=2*p*k := by
  classical
  have hc (j : Fin r × Bool) : rotatedWalkCoverage H p α hα
      (highFamilySeed H p hp α hα hn a b P hP j).2.2 e=
      if c.val ∈ (P j.1).edges then p else 0 := by
    rw [rotatedWalkCoverage_external H p α hα _ c e he]
    dsimp only [highFamilySeed]
    rw [highLift_external_seed_count H p hp α hα]
    rcases j with ⟨i,s⟩
    cases s
    · rfl
    · simp [orientedBaseFamily,Walk.edges_reverse]
  have hf := hcover c.val c.property
  rw [Finset.card_eq_sum_ones,Finset.sum_filter] at hf
  have hs : (∑ i : Fin r,if c.val ∈ (P i).edges then p else 0)=p*k := by
    calc
      _ = p*(∑ i : Fin r,if c.val ∈ (P i).edges then 1 else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        split_ifs <;> simp
      _ = p*k := by rw [hf]
  rw [show (∑ j : Fin r × Bool,rotatedWalkCoverage H p α hα
      (highFamilySeed H p hp α hα hn a b P hP j).2.2 e)=
      ∑ j : Fin r × Bool,if c.val ∈ (P j.1).edges then p else 0 from
        Finset.sum_congr rfl (fun j _ => hc j)]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [Finset.sum_add_distrib,hs]
  ring

theorem highFamilySeed_vertical_coverage
    (hn : 2 ≤ Fintype.card V) {r t : ℕ} (a b : Fin r → V)
    (P : ∀ i,H.Walk (a i) (b i)) (hP : ∀ i,(P i).IsHamiltonian)
    (hend : ∀ x,(∑ i : Fin r,
      ((if x=a i then 1 else 0)+(if x=b i then 1 else 0)))=t)
    (x : V) (e : (bundle H p α hα).edgeSet)
    (he : e ∈ verticalEdgeClass H p α hα x) :
    (∑ j : Fin r × Bool,rotatedWalkCoverage H p α hα
      (highFamilySeed H p hp α hα hn a b P hP j).2.2 e)=(p-1)*t := by
  classical
  have hc (i : Fin r) :
      (∑ s : Bool,rotatedWalkCoverage H p α hα
        (highFamilySeed H p hp α hα hn a b P hP (i,s)).2.2 e)=
      (p-1)*((if x=a i then 1 else 0)+(if x=b i then 1 else 0)) := by
    simp only [Fintype.sum_bool]
    rw [rotatedWalkCoverage_vertical H p α hα hp _ x e he,
      rotatedWalkCoverage_vertical H p α hα hp _ x e he]
    have hni : 2 ≤ (P i).support.length := by
      rw [hamiltonian_support_length H (P i) (hP i)]
      exact hn
    simpa [highFamilySeed,orientedBaseFamily,add_comm] using
      highLift_vertical_seed_count_pair_reverse H p hp α hα (P i) (hP i) hni x
  calc
    _ = ∑ i : Fin r,∑ s : Bool,rotatedWalkCoverage H p α hα
        (highFamilySeed H p hp α hα hn a b P hP (i,s)).2.2 e := by
      rw [Fintype.sum_prod_type]
    _ = ∑ i : Fin r,(p-1)*
        ((if x=a i then 1 else 0)+(if x=b i then 1 else 0)) :=
      Finset.sum_congr rfl (fun i _ => hc i)
    _ = (p-1)*t := by rw [← Finset.mul_sum,hend x]

theorem bundle_edge_class_cases (e : (bundle H p α hα).edgeSet) :
    (∃ x : V,e ∈ verticalEdgeClass H p α hα x) ∨
      ∃ c : H.edgeSet,e ∈ externalEdgeClass H p α hα c :=
  bundle_edge_classification H p α hα e

include hp in
/-- Intended final cyclic-voltage closure theorem. Source construction
only until separately compiled; no scalar profile assumptions occur. -/
theorem fair_cyclic_voltage_bundle
    (delta : ℕ) (hn : 2 ≤ Fintype.card V)
    (hreg : ∀ v,H.degree v=delta) (hfair : Fair H) :
    Fair (bundle H p α hα) := by
  classical
  obtain ⟨r,k,hr,hk,a,b,P,hP,hcover⟩ := hfair
  obtain ⟨t,_,hfamily,hendpoint,_,hend⟩ :=
    exists_uniform_endpoint_count_of_fair_regular_family H delta r k
      hn hreg a b P hP hcover
  have hd : 1 ≤ delta := by
    have hp0 : 0 < 2*r*(Fintype.card V-1) :=
      Nat.mul_pos (by omega) (by omega)
    rw [hfamily] at hp0
    by_contra h
    have hz : delta=0 := by omega
    rw [hz] at hp0
    simp at hp0
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp
    (show 0 < Fintype.card V by omega)
  have hdn : delta ≤ Fintype.card V-1 := by
    have hh := H.degree_lt_card_verts v
    rw [hreg v] at hh
    omega
  let A := 2*r*(p-1)-2*k
  let B := 2*p*k-(p-1)*t
  have hbal := cyclic_bundle_positive_balance
    (Fintype.card V) delta p r k t hn hd hdn hp hk hfamily hendpoint
  change 0 < A ∧ 0 < B ∧
    B*(2*r*(p-1))+A*((p-1)*t)=B*(2*k)+A*(2*p*k) ∧
    0 < B*(2*k)+A*(2*p*k) at hbal
  obtain ⟨hA,hB,heq,hK⟩ := hbal
  let J := (Fin r × Bool) × Multiplicative (ZMod p)
  have : Nonempty J := ⟨((⟨0,hr⟩,false),1)⟩
  let L : J → Σ x : V × ZMod p, Σ y : V × ZMod p,
      (bundle H p α hα).Walk x y := fun j =>
    deckMappedPackedWalk H p α hα
      (lowFamilySeed H p hp α hα a b P hP j.1) j.2
  let U : J → Σ x : V × ZMod p, Σ y : V × ZMod p,
      (bundle H p α hα).Walk x y := fun j =>
    deckMappedPackedWalk H p α hα
      (highFamilySeed H p hp α hα hn a b P hP j.1) j.2
  have hL (j : J) : (L j).2.2.IsHamiltonian :=
    deckMappedPackedWalk_isHamiltonian H p α hα _
      (lowFamilySeed_isHamiltonian H p hp α hα a b P hP j.1) j.2
  have hU (j : J) : (U j).2.2.IsHamiltonian :=
    deckMappedPackedWalk_isHamiltonian H p α hα _
      (highFamilySeed_isHamiltonian H p hp α hα hn a b P hP j.1) j.2
  apply fair_of_two_positive_weighted_families (bundle H p α hα)
    (fun j => (L j).1) (fun j => (L j).2.1)
    (fun j => (U j).1) (fun j => (U j).2.1)
    (fun j => (L j).2.2) (fun j => (U j).2.2)
    hL hU B A (B*(2*k)+A*(2*p*k)) hB hK
  intro e he
  let e' : (bundle H p α hα).edgeSet := ⟨e,he⟩
  have hLC := deckMappedPackedFamily_coverage H p α hα
    (lowFamilySeed H p hp α hα a b P hP) e'
  have hUC := deckMappedPackedFamily_coverage H p α hα
    (highFamilySeed H p hp α hα hn a b P hP) e'
  change (Finset.univ.filter fun j : J => e ∈ (L j).2.2.edges).card=
    ∑ j : Fin r × Bool,rotatedWalkCoverage H p α hα
      (lowFamilySeed H p hp α hα a b P hP j).2.2 e' at hLC
  change (Finset.univ.filter fun j : J => e ∈ (U j).2.2.edges).card=
    ∑ j : Fin r × Bool,rotatedWalkCoverage H p α hα
      (highFamilySeed H p hp α hα hn a b P hP j).2.2 e' at hUC
  rw [hLC,hUC]
  rcases bundle_edge_class_cases H p α hα e' with ⟨x,hx⟩ | ⟨c,hc⟩
  · rw [lowFamilySeed_vertical_coverage H p hp α hα a b P hP x e' hx,
      highFamilySeed_vertical_coverage H p hp α hα hn a b P hP hend x e' hx]
    exact heq
  · rw [lowFamilySeed_external_coverage H p hp α hα a b P hP hcover c e' hc,
      highFamilySeed_external_coverage H p hp α hα hn a b P hP hcover c e' hc]

#print axioms highFamilySeed_external_coverage
#print axioms highFamilySeed_vertical_coverage
#print axioms bundle_edge_class_cases
#print axioms fair_cyclic_voltage_bundle
end
end GillibertFairTraversal.CyclicVoltage
