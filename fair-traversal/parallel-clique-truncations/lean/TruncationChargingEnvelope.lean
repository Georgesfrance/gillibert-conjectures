import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace GillibertFairTraversal

/-- Exact charging algebra for the LOW and HIGH actual-path bounds.
No sign assumption on the external edge weight beta or size threshold
on N is used. This lemma does not itself assert existence of the paths. -/
theorem truncation_charging_envelope
    (N d D beta R B low high : ℝ) (hd : 4 ≤ d) (hB : 0 ≤ B)
    (hrow : D ≤ B+(d-3)*R)
    (hlow : (N-1)*beta+N*D+2*R ≤ low)
    (hhigh : N*beta+(N-1)*D+(D+(B-D)/(d-3)) ≤ high) :
    (N*d-1)*(D+beta)/d ≤ low ∨ (N*d-1)*(D+beta)/d ≤ high := by
  have hdpos : 0 < d := by linarith
  have hden : 0 < d-3 := by linarith
  have hdcoef : 0 < d-1 := by linarith
  let target := (N*d-1)*(D+beta)/d
  let lowBound := (N-1)*beta+N*D+2*R
  let highBound := N*beta+(N-1)*D+(D+(B-D)/(d-3))
  have hid : lowBound+(d-1)*highBound-d*target =
      2*R+((d-1)*B-2*D)/(d-3) := by
    dsimp [lowBound,highBound,target]
    field_simp [ne_of_gt hdpos,ne_of_gt hden]
    ring
  have hnum : 0 ≤ 2*R*(d-3)+(d-1)*B-2*D := by
    have hprod : 0 ≤ (d-3)*B := mul_nonneg (le_of_lt hden) hB
    nlinarith [hrow]
  have hnonneg : 0 ≤ 2*R+((d-1)*B-2*D)/(d-3) := by
    have hh : 0 ≤ (2*R*(d-3)+(d-1)*B-2*D)/(d-3) := div_nonneg hnum (le_of_lt hden)
    convert hh using 1
    field_simp [ne_of_gt hden]
    ring
  have hbounds : lowBound+(d-1)*highBound ≤ low+(d-1)*high :=
    add_le_add hlow (mul_le_mul_of_nonneg_left hhigh (le_of_lt hdcoef))
  by_contra hn
  have hl : low < target := lt_of_not_ge (fun h => hn (Or.inl h))
  have hh : high < target := lt_of_not_ge (fun h => hn (Or.inr h))
  have hmul := mul_lt_mul_of_pos_left hh hdcoef
  nlinarith [hid,hnonneg,hbounds]

#print axioms truncation_charging_envelope
end GillibertFairTraversal
