import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! SOURCE ONLY, NOT CHECKED. Exact positive natural repetitions for
the cyclic-strip LOW family and an orthant-balanced HIGH family.
The parameters are c=r+1 and mu=q+2; no truncated subtraction is used.
Actual paths and their profiles remain separate graph obligations. -/
namespace GillibertFairTraversal.CyclicTwoChoice.NaturalBalancing

def matchingCount (r q : ℕ) : ℕ := (r+1)*(q+2)
def highRimTotal (r q : ℕ) : ℕ := r*(q+2)+q+1
def lowCoefficient (r q : ℕ) : ℕ := matchingCount r q+1
def highCoefficient (r q : ℕ) : ℕ := (r+1)*(2*q+1)+2
def target (r q D : ℕ) : ℕ :=
  2*D*(2*r*(q+2)+2*q+3)*((r+1)*(q+1)+1)

theorem matchingCount_eq_highRimTotal_add_one (r q : ℕ) :
    matchingCount r q = highRimTotal r q+1 := by
  unfold matchingCount highRimTotal
  ring

theorem coefficients_pos (r q : ℕ) :
    0 < lowCoefficient r q ∧ 0 < highCoefficient r q := by
  constructor
  · unfold lowCoefficient
    positivity
  · unfold highCoefficient
    positivity

theorem target_pos (r q D : ℕ) (hD : 0 < D) : 0 < target r q D := by
  unfold target
  positivity

theorem weighted_matching_profile (r q D : ℕ) :
    lowCoefficient r q*D*(2*r)+
      2*highCoefficient r q*(D*matchingCount r q)=target r q D := by
  unfold lowCoefficient highCoefficient matchingCount target
  ring

theorem weighted_rim_profile (r q D H : ℕ)
    (hH : 2*H=D*highRimTotal r q) :
    lowCoefficient r q*D*((r+1)*(2*q+3))+
      2*highCoefficient r q*H=target r q D := by
  calc
    _ = lowCoefficient r q*D*((r+1)*(2*q+3))+
        highCoefficient r q*(2*H) := by ring
    _ = lowCoefficient r q*D*((r+1)*(2*q+3))+
        highCoefficient r q*(D*highRimTotal r q) := by rw [hH]
    _ = target r q D := by
      unfold lowCoefficient highCoefficient matchingCount highRimTotal target
      ring

#print axioms matchingCount_eq_highRimTotal_add_one
#print axioms coefficients_pos
#print axioms target_pos
#print axioms weighted_matching_profile
#print axioms weighted_rim_profile
end GillibertFairTraversal.CyclicTwoChoice.NaturalBalancing
