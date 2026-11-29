import FairStrongSquareAssembly
import FairStrongSnakeWeights
namespace GillibertFairTraversal.StrongSnake
open SimpleGraph Finset CartesianCoverage CartesianTraversal
namespace Rectangular

theorem actual_weights (x y d e r s k l t u : ℕ) (hx : 0<x) (hy : 0<y) (hd : 0<d) (he : 0<e)
    (hk : 0<k) (hl : 0<l) (ht : t*x=d*k) (hu : u*y=e*l)
    (hr : d*k+t=2*r) (hs : e*l+u=2*s)
    (ha : x*(d+e+d*e)≤(x*y+x+y)*d) (hb : y*(d+e+d*e)≤(x*y+x+y)*e) :
    ∃ a b c K : ℕ, 0<c ∧ 0<K ∧
     a*(2*s*k)+b*(u*k)+c*(2*u*k)=K ∧
     a*(t*l)+b*(2*r*l)+c*(2*t*l)=K ∧ c*(2*k*l)=K := by
  obtain ⟨a,b,c,K,hK,hc,A,B,C⟩ := mix_weights x y d e hx hy hd he ha hb
  have rr : 2*r=t*(x+1) := by rw [←hr,←ht]; ring
  have ss : 2*s=u*(y+1) := by rw [←hs,←hu]; ring
  have ar : (a*(y+1)+b+c)*x=K*d := by convert A using 1 <;> ring
  have br : (a+b*(x+1)+c)*y=K*e := by convert B using 1 <;> ring
  have row : (a*(y+1)+b+c)*u=l*c := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hx hy)
    calc
      _ = ((a*(y+1)+b+c)*x)*(u*y) := by ring
      _ = (K*d)*(e*l) := by rw [ar,hu]
      _ = l*(c*(x*y)) := by rw [C]; ring
      _ = _ := by ring
  have col : (a+b*(x+1)+c)*t=k*c := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hx hy)
    calc
      _ = ((a+b*(x+1)+c)*y)*(t*x) := by ring
      _ = (K*e)*(d*k) := by rw [br,ht]
      _ = k*(c*(x*y)) := by rw [C]; ring
      _ = _ := by ring
  refine ⟨2*a,2*b,c,c*(2*k*l),hc,by positivity,?_,?_,rfl⟩
  · rw [ss]; calc
      _ = ((a*(y+1)+b+c)*u)*(2*k) := by ring
      _ = _ := by rw [row]; ring
  · rw [rr]; calc
      _ = ((a+b*(x+1)+c)*t)*(2*l) := by ring
      _ = _ := by rw [col]; ring

end Rectangular
end GillibertFairTraversal.StrongSnake