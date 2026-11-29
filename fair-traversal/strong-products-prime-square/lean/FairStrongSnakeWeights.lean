import Mathlib.Tactic

namespace GillibertFairTraversal.StrongSnake

/-- Here x,y are the factor orders minus one, and d,e are the degrees.
The three profiles are (x*(y+1),y,0), (x,y*(x+1),0), (x,y,x*y).
These integral mixture weights enforce coverage in the ratio d:e:d*e. -/
theorem mix_weights (x y d e : ℕ) (hx : 0 < x) (hy : 0 < y)
    (hd : 0 < d) (he : 0 < e)
    (ha : x*(d+e+d*e) ≤ (x*y+x+y)*d)
    (hb : y*(d+e+d*e) ≤ (x*y+x+y)*e) :
    ∃ a b c k : ℕ, 0 < k ∧ 0 < c ∧
      a*(x*(y+1)) + b*x + c*x = k*d ∧
      a*y + b*(y*(x+1)) + c*y = k*e ∧
      c*(x*y) = k*(d*e) := by
  let L := x*y+x+y
  let T := d+e+d*e
  let a := L*d-x*T
  let b := L*e-y*T
  have hA : a+x*T = L*d := Nat.sub_add_cancel ha
  have hB : b+y*T = L*e := Nat.sub_add_cancel hb
  have hs : a+b+L*(d*e) = T*(x*y) := by
    apply Nat.add_right_cancel (m := x*T+y*T)
    calc
      _ = (a+x*T)+(b+y*T)+L*(d*e) := by ring
      _ = _ := by rw [hA,hB]; dsimp [L,T]; ring
  refine ⟨a,b,L*(d*e),L*(x*y), by dsimp [L]; positivity, by dsimp [L]; positivity, ?_, ?_, by ring⟩
  · calc
      _ = (a+b+L*(d*e))*x + a*(x*y) := by ring
      _ = (a+x*T)*(x*y) := by rw [hs]; ring
      _ = _ := by rw [hA]; ring
  · calc
      _ = (a+b+L*(d*e))*y + b*(x*y) := by ring
      _ = (b+y*T)*(x*y) := by rw [hs]; ring
      _ = _ := by rw [hB]; ring

/-- The mixture always exists for equal orders and equal degrees, including cliques. -/
theorem square_mix_weights (x d : ℕ) (hd : 0 < d) (hdx : d ≤ x) :
    ∃ a b c k : ℕ, 0 < k ∧ 0 < c ∧
      a*(x*(x+1)) + b*x + c*x = k*d ∧
      a*x + b*(x*(x+1)) + c*x = k*d ∧
      c*(x*x) = k*(d*d) := by
  have h := Nat.mul_le_mul_left (x*d) hdx
  have hfit : x*(d+d+d*d) ≤ (x*x+x+x)*d := by nlinarith only [h]
  exact mix_weights x x d d (by omega) (by omega) hd hd hfit hfit

#print axioms mix_weights
#print axioms square_mix_weights
end GillibertFairTraversal.StrongSnake