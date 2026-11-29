import FairStrongPathSnake
namespace GillibertFairTraversal.StrongSnake
open SimpleGraph Finset

def columnImage {m : ℕ} (rev : Bool) (x : Fin m) : Fin m := if rev then x.rev else x

/-- Output position when x denotes geometric column before the independent reversal. -/
def pos {n m : ℕ} (p : Fin 2) (rev : Bool) (x : Fin m) (j : Fin n) :
    Fin m × Fin n := (columnImage rev x, if active p x then partner p j else j)

theorem atCell_eq_pos {m n : ℕ} (p : Fin 2) (rev : Bool) (j : Fin n) (i : Fin m) :
    atCell p rev (j,i)=pos p rev (column j i) j := rfl

theorem active_alternates {m : ℕ} (p : Fin 2) {x y : Fin m} (step : x.val+1=y.val) :
    active p x ↔ ¬active p y := by
  unfold active
  have := p.isLt
  split_ifs <;> omega

theorem partner_fixed {n : ℕ} (p : Fin 2) (j : Fin n) :
    partner p j=j ↔ (j.val=0 ∧ p.val=1) ∨ (j.val+1=n ∧ j.val%2=p.val) := by
  rw [Fin.ext_iff]
  simp only [partner]
  have := j.isLt
  have := p.isLt
  split_ifs <;> omega

/-- A horizontal step between geometric columns x and y is horizontal at
rank w precisely for stationary row j=w, and never at any other rank. -/
theorem horizontal_row_iff {m n : ℕ} (p : Fin 2) (rev : Bool) {x y : Fin m}
    (step : x.val+1=y.val) (j w : Fin n) :
    (pos p rev x j).2=w ∧ (pos p rev y j).2=w ↔ j=w ∧ partner p j=j := by
  have alt := active_alternates p step
  by_cases hx : active p x
  · have hy := alt.mp hx
    simp [pos,hx,hy]; grind
  · have hy : active p y := by tauto
    simp [pos,hx,hy]; grind

/-- Summing over the two phases leaves one horizontal copy at each endpoint
of the second factor path, and zero copies at every other rank. -/
theorem stationary_phase_count {n : ℕ} (j : Fin n) :
    (∑ p : Fin 2,if partner p j=j then 1 else 0 : ℕ)=
      (if j.val=0 then 1 else 0)+(if j.val+1=n then 1 else 0) := by
  simp only [Fin.sum_univ_two,partner_fixed]
  change (if _ then 1 else 0 : ℕ)+(if _ then 1 else 0)=_
  simp only [Fin.val_zero,Fin.val_one,Nat.zero_ne_one,false_and,and_false,and_true,false_or,or_false]
  have := j.isLt
  split_ifs <;> omega

theorem horizontal_atlas {m n : ℕ} (rev : Bool) {x y : Fin m}
    (step : x.val+1=y.val) (w : Fin n) :
    (∑ p : Fin 2,∑ j : Fin n,
      if (pos p rev x j).2=w ∧ (pos p rev y j).2=w then 1 else 0 : ℕ)=
      (if w.val=0 then 1 else 0)+(if w.val+1=n then 1 else 0) := by
  classical
  simp_rw [horizontal_row_iff _ _ step]
  rw [←stationary_phase_count]
  apply sum_congr rfl
  intro p _
  rw [sum_eq_single w]
  · simp
  · intro j _ ne; simp [ne]
  · simp

/-- The connector has the same unordered row endpoints after shearing. -/
theorem connector_image {m n : ℕ} (p : Fin 2) (rev : Bool) (x : Fin m) (i j : Fin n)
    (step : i.val+1=j.val)
    (endcol : (i.val%2=0 ∧ x.val+1=m) ∨ (i.val%2=1 ∧ x.val=0)) :
    s(pos p rev x i,pos p rev x j)=s((columnImage rev x,i),(columnImage rev x,j)) := by
  by_cases hx : active p x
  · have hpar : i.val%2=p.val := by
      have := p.isLt
      have := x.isLt
      unfold active at hx
      split_ifs at hx <;> omega
    have lo : partner p i=j := by
      apply Fin.ext
      have := j.isLt
      simp [partner,hpar,show i.val+1<n by omega,step]
    have hi := congrArg (partner p) lo
    rw [partner_twice] at hi
    apply Sym2.eq_iff.mpr; right
    simp [pos,hx,lo,←hi]
  · simp [pos,hx]

theorem connector_reflection_count {m : ℕ} (x u : Fin m) (endcol : x.val=0 ∨ x.val+1=m) :
    (∑ rev : Bool,if columnImage rev x=u then 1 else 0 : ℕ)=
      (if u.val=0 then 1 else 0)+(if u.val+1=m then 1 else 0) := by
  rw [Fintype.sum_bool]
  simp only [columnImage,Bool.false_eq_true,ite_false,ite_true]
  have revval : x.rev.val=m-(x.val+1) := rfl
  simp only [Fin.ext_iff]
  have := x.isLt
  have := u.isLt
  split_ifs <;> omega

#print axioms horizontal_atlas
#print axioms connector_image
#print axioms connector_reflection_count
end GillibertFairTraversal.StrongSnake