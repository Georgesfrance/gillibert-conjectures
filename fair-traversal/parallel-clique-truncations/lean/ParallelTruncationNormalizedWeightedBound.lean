import ParallelTruncationLowFromBasePath
import ParallelTruncationHighFromBasePath
import ConstantRowTwoPortBound
import TruncationChargingEnvelope

/-! Lean-verified: actual LOW and HIGH paths imply the exact weighted
target with no size threshold and no sign restriction on beta. The
normalized local conditions are intermediate data; the arc-action
wrapper must derive them rather than assume them at the final theorem. -/

namespace GillibertFairTraversal.ParallelTruncationNormalizedBound

open SimpleGraph ParallelWeightedPorts ParallelPathPorts ParallelTruncationHighChoice
open ParallelTruncationLowFromBase ParallelTruncationHighFromBase ConstantRowTwoPortBound
open InvariantThresholds IntrinsicTwoValueGain CompleteWeightReindexing

variable {V : Type} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj] (m : ℕ)

theorem exists_normalized_weighted_hamiltonian_bound
    {r : ℕ} (hreg : ∀ v, H.degree v = r) (hr : 2 ≤ r) (hm : 2 ≤ m)
    {a b : V} (p : H.Walk a b) (hp : p.IsHamiltonian)
    (w : Sym2 (ParallelPort H m) → ℝ) (D R beta : ℝ) (hR : 0 ≤ R)
    (hbeta : ∀ a : ParallelPort H m, w s(a,parallelMate H m a) = beta)
    (hrows : ∀ v, ∀ x : Fibre H m v, rowWeight (fibreWeight H m w v) x = D)
    (htrans : ∀ v, WeightTransitive (fibreWeight H m w v))
    (hexhi : ∀ v, ∃ x y : Fibre H m v, x ≠ y ∧ fibreWeight H m w v s(x,y) = R)
    (hexlo : ∀ v, ∃ x y : Fibre H m v, x ≠ y ∧ fibreWeight H m w v s(x,y) = 0)
    (hinterval : ∀ v, ∀ x y : Fibre H m v, x ≠ y →
      0 ≤ fibreWeight H m w v s(x,y) ∧ fibreWeight H m w v s(x,y) ≤ R) :
    ∃ c e : ParallelPort H m, ∃ P : (parallelCliqueTruncation H m).Walk c e,
      P.IsHamiltonian ∧
        (((Fintype.card V : ℝ)*(r*m : ℝ)-1)*(D+beta)/(r*m : ℝ)) ≤ graphWalkWeight w P := by
  classical
  have hd : 4 ≤ r*m := by nlinarith
  obtain ⟨hlen,c0,c1,hc,c₁,e₁,P₁,hP₁,hHigh⟩ :=
    exists_parallel_high_from_base_hamiltonian H m hreg hr hm p hp
      w D R beta hR hbeta hrows htrans hexhi hexlo
  obtain ⟨c₀,e₀,P₀,hP₀,hLow⟩ := exists_low_from_base_hamiltonian H m hreg (by omega) hd c0 p hp
    w D R beta hR hbeta hrows htrans hexhi hexlo
  let i1 : Fin (p.length+1) := ⟨1,by omega⟩
  let v := p.getVert i1.val
  let s : Fibre H m v := incomingPort H m p i1 (by change (0 : ℕ) < 1; omega) c0
  let u : Fibre H m v := entryPort H m p (by omega) c0 c1 i1
  let t : Fibre H m v := exitPort H m p c0 c1 i1 (by change 1 < p.length; omega)
  obtain ⟨hrs,hts,hrt⟩ := pivot_ports_distinct H m p hp hlen c0 c1 hc
  let B := w s(s.val,u.val)+w s(s.val,t.val)
  have hB : 0 ≤ B := by
    have hr := (hinterval v s u hrs.symm).1
    have ht := (hinterval v s t hts.symm).1
    change 0 ≤ w s(s.val,u.val) at hr
    change 0 ≤ w s(s.val,t.val) at ht
    exact add_nonneg hr ht
  have hrow := row_le_two_ports_and_range (fibreWeight H m w v) R s u t hrs hts hrt
    (fun x hx => (hinterval v s x hx.symm).2)
  rw [hrows v s,card_fibre H m hreg v] at hrow
  change D ≤ B+((r*m-3 : ℕ) : ℝ)*R at hrow
  have hd3 : 3 ≤ r*m := by omega
  have hrowReal : D ≤ B+((r*m : ℝ)-3)*R := by
    simpa only [Nat.cast_sub hd3,Nat.cast_ofNat,Nat.cast_mul] using hrow
  have hNpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨a⟩
  have hN : 1 ≤ Fintype.card V := by omega
  have hLowReal : ((Fintype.card V : ℝ)-1)*beta+(Fintype.card V : ℝ)*D+2*R ≤
      graphWalkWeight w P₀ := by
    simpa only [Nat.cast_sub hN,Nat.cast_one] using hLow
  have hHighReal : (Fintype.card V : ℝ)*beta+((Fintype.card V : ℝ)-1)*D+
      (D+(B-D)/((r*m : ℝ)-3)) ≤ graphWalkWeight w P₁ := by
    change (Fintype.card V : ℝ)*beta+((Fintype.card V-1 : ℕ) : ℝ)*D+
      (D+(B-D)/((r*m-3 : ℕ) : ℝ)) ≤ graphWalkWeight w P₁ at hHigh
    simpa only [Nat.cast_sub hN,Nat.cast_one,Nat.cast_sub hd3,Nat.cast_ofNat,Nat.cast_mul] using hHigh
  have hdc : (4 : ℝ) ≤ (r*m : ℝ) := by exact_mod_cast hd
  rcases truncation_charging_envelope (Fintype.card V : ℝ) (r*m : ℝ) D beta R B
      (graphWalkWeight w P₀) (graphWalkWeight w P₁) hdc hB hrowReal hLowReal hHighReal with h | h
  · exact ⟨c₀,e₀,P₀,hP₀,h⟩
  · exact ⟨c₁,e₁,P₁,hP₁,h⟩

end GillibertFairTraversal.ParallelTruncationNormalizedBound

#print axioms GillibertFairTraversal.ParallelTruncationNormalizedBound.exists_normalized_weighted_hamiltonian_bound
