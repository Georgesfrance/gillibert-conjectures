import TruncationLowFromBasePath
import TruncationHighFromBasePath
import ConstantRowTwoPortBound
import TruncationChargingEnvelope

/-! Verified: actual LOW and HIGH paths imply the exact weighted
target with no size threshold and no sign restriction on beta. The
normalized local conditions are intermediate data; the arc-action
wrapper must derive them rather than assume them at the final theorem. -/

namespace GillibertFairTraversal.TruncationNormalizedBound

open SimpleGraph WeightedTruncationPorts HamiltonianPathPorts HamiltonianChordIndex
open TruncationLowFromBase TruncationHighFromBase ConstantRowTwoPortBound
open InvariantThresholds IntrinsicTwoValueGain CompleteWeightReindexing

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj]

theorem exists_normalized_weighted_hamiltonian_bound
    {d : ℕ} (hreg : ∀ v, H.degree v = d) (hd : 4 ≤ d)
    {a b : V} (p : H.Walk a b) (hp : p.IsHamiltonian)
    (w : Sym2 H.Dart → ℝ) (D R beta : ℝ) (hR : 0 ≤ R)
    (hbeta : ∀ a : H.Dart, w s(a,a.symm) = beta)
    (hrows : ∀ v, ∀ x : Fibre H v, rowWeight (fibreWeight H w v) x = D)
    (htrans : ∀ v, WeightTransitive (fibreWeight H w v))
    (hexhi : ∀ v, ∃ x y : Fibre H v, x ≠ y ∧ fibreWeight H w v s(x,y) = R)
    (hexlo : ∀ v, ∃ x y : Fibre H v, x ≠ y ∧ fibreWeight H w v s(x,y) = 0)
    (hinterval : ∀ v, ∀ x y : Fibre H v, x ≠ y →
      0 ≤ fibreWeight H w v s(x,y) ∧ fibreWeight H w v s(x,y) ≤ R) :
    ∃ c e : H.Dart, ∃ P : (cliqueTruncation H).Walk c e,
      P.IsHamiltonian ∧
        (((Fintype.card V : ℝ)*(d : ℝ)-1)*(D+beta)/(d : ℝ)) ≤ graphWalkWeight w P := by
  classical
  obtain ⟨c₀,e₀,P₀,hP₀,hLow⟩ := exists_low_from_base_hamiltonian H hreg hd p hp
    w D R beta hR hbeta hrows htrans hexhi hexlo
  obtain ⟨j,hj2,hj,hau,c₁,e₁,P₁,hP₁,hHigh⟩ :=
    exists_high_from_base_hamiltonian H hreg hd p hp
      w D R beta hR hbeta hrows htrans hexhi hexlo
  let v := p.getVert j.val
  let s : Fibre H v := ⟨singletonDart H p j (by omega),rfl⟩
  let r : Fibre H v := ⟨(chordDart H p j hau).symm,rfl⟩
  let t : Fibre H v := ⟨outgoing H p ⟨j.val,hj⟩,rfl⟩
  have hrs : r ≠ s := by
    intro he
    have hh := singleton_ne_chord_reverse H p hp j hj2 hau
    apply hh
    simpa only [r,s,singletonDart_eq_incoming] using (congrArg Subtype.val he).symm
  have hts : t ≠ s := by
    intro he
    have hh := interior_ports_ne H p hp j (by omega) hj
    apply hh
    simpa only [t,s,singletonDart_eq_incoming] using (congrArg Subtype.val he).symm
  have hrt : r ≠ t := by
    intro he
    exact chord_reverse_ne_pivot_outgoing H p hp j hj hau (congrArg Subtype.val he)
  let B := w s(s.val,r.val)+w s(s.val,t.val)
  have hB : 0 ≤ B := by
    have hr := (hinterval v s r hrs.symm).1
    have ht := (hinterval v s t hts.symm).1
    change 0 ≤ w s(s.val,r.val) at hr
    change 0 ≤ w s(s.val,t.val) at ht
    exact add_nonneg hr ht
  have hrow := row_le_two_ports_and_range (fibreWeight H w v) R s r t hrs hts hrt
    (fun x hx => (hinterval v s x hx.symm).2)
  rw [hrows v s,card_fibre H hreg v] at hrow
  change D ≤ B+((d-3 : ℕ) : ℝ)*R at hrow
  have hd3 : 3 ≤ d := by omega
  have hrowReal : D ≤ B+((d : ℝ)-3)*R := by
    simpa only [Nat.cast_sub hd3,Nat.cast_ofNat] using hrow
  have hNpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨a⟩
  have hN : 1 ≤ Fintype.card V := by omega
  have hLowReal : ((Fintype.card V : ℝ)-1)*beta+(Fintype.card V : ℝ)*D+2*R ≤
      graphWalkWeight w P₀ := by
    simpa only [Nat.cast_sub hN,Nat.cast_one] using hLow
  have hHighReal : (Fintype.card V : ℝ)*beta+((Fintype.card V : ℝ)-1)*D+
      (D+(B-D)/((d : ℝ)-3)) ≤ graphWalkWeight w P₁ := by
    change (Fintype.card V : ℝ)*beta+((Fintype.card V-1 : ℕ) : ℝ)*D+
      (D+(B-D)/((d-3 : ℕ) : ℝ)) ≤ graphWalkWeight w P₁ at hHigh
    simpa only [Nat.cast_sub hN,Nat.cast_one,Nat.cast_sub hd3,Nat.cast_ofNat] using hHigh
  have hdc : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  rcases truncation_charging_envelope (Fintype.card V : ℝ) (d : ℝ) D beta R B
      (graphWalkWeight w P₀) (graphWalkWeight w P₁) hdc hB hrowReal hLowReal hHighReal with h | h
  · exact ⟨c₀,e₀,P₀,hP₀,h⟩
  · exact ⟨c₁,e₁,P₁,hP₁,h⟩

end GillibertFairTraversal.TruncationNormalizedBound

#print axioms GillibertFairTraversal.TruncationNormalizedBound.exists_normalized_weighted_hamiltonian_bound
