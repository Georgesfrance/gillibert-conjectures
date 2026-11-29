import FairStrongRectangularWeights
namespace GillibertFairTraversal.StrongSnake.Rectangular

theorem at_least_one_budget (x y d e : ℕ) (hd : d≤x) (he : e≤y) :
    y*(d+e+d*e)≤(x*y+x+y)*e ∨ x*(d+e+d*e)≤(x*y+x+y)*d := by
  rcases le_total (y*d) (x*e) with h|h
  · left; nlinarith only [h,Nat.mul_le_mul_right (y*e) hd]
  · right; nlinarith only [h,Nat.mul_le_mul_right (x*d) he]

theorem odd_actual_weights (x y d e r s k l t u : ℕ) (hx : 0<x) (hy : 0<y) (hd : 0<d) (he : 0<e)
    (hey : e≤y) (hsP : 0<s) (hk : 0<k) (ht : t*x=d*k) (hu : u*y=e*l)
    (hr : d*k+t=2*r) (hs : e*l+u=2*s)
    (hb : y*(d+e+d*e)≤(x*y+x+y)*e) :
    ∃ a b c K : ℕ, 0<c ∧ 0<K ∧
     a*(2*s*k)+b*(u*k)=K ∧ a*(t*l)+b*(2*r*l)+c*(e*t*l)=K ∧ c*(2*s*k)=K := by
  let L:=x*y+x+y
  let T:=d+e+d*e
  let z:=L*e-y*T
  have h : z+y*T=L*e := Nat.sub_add_cancel hb
  have zle : z≤L*(d*y) := calc
    z ≤ L*e := Nat.sub_le _ _
    _ ≤ L*(d*y) := Nat.mul_le_mul_left _ (hey.trans (Nat.le_mul_of_pos_left _ hd))
  let a:=L*(d*y)-z
  have az : a+z=L*(d*y) := Nat.sub_add_cancel zle
  let b:=(y+1)*z
  let c:=L*d*e*y
  have ar : e*(a*(y+1)+b)=c*(y+1) := by
    dsimp [b,c]; nlinarith only [congrArg (fun j : ℕ => e*(y+1)*j) az]
  have br : d*y*(a+b*(x+1)+c)=c*x*(y+1) := by
    dsimp [b,c,L] at *
    dsimp [T] at h
    nlinarith only [congrArg (fun j : ℕ => d*y*j) az,congrArg (fun j : ℕ => d*y*(x*y+x+y)*j) h]
  have rr : 2*r=t*(x+1) := by rw [←hr,←ht]; ring
  have ss : 2*s=u*(y+1) := by rw [←hs,←hu]; ring
  have hc : 0<c := by dsimp [c,L]; positivity
  refine ⟨e*a,e*b,c,c*(2*s*k),hc,by positivity,?_,?_,rfl⟩
  · rw [ss]; calc
      _ = (e*(a*(y+1)+b))*(u*k) := by ring
      _ = _ := by rw [ar]; ring
  · apply Nat.eq_of_mul_eq_mul_right hx
    rw [ss,rr]; calc
      _ = (a+b*(x+1)+c)*(t*x)*(e*l) := by ring
      _ = (d*y*(a+b*(x+1)+c))*(k*u) := by rw [ht,←hu]; ring
      _ = _ := by rw [br]; ring

#print axioms odd_actual_weights
end GillibertFairTraversal.StrongSnake.Rectangular