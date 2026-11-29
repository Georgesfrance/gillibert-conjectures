import FairPairedQuaternionPrimePowers

namespace GillibertFairTraversal.QuaternionOddPrimePair
open QuaternionPrimitive PairedPrimeRouting QuaternionPrimePowers

private def good (p k : Nat) (i : Fin 3) : Prop :=
  if i=0 then ¬p ∣ 5+6*k else if i=1 then ¬p ∣ 3+6*k else ¬p ∣ 1+4*k ∧ ¬p ∣ 2+3*k

private theorem disjoint (p k : Nat) (prime : Prime p) (odd : p%2=1)
    (h3 : p≠3) (h7 : p≠7) :
    (good p k 0 ∧ good p k 1) ∨ (good p k 0 ∧ good p k 2) ∨ (good p k 1 ∧ good p k 2) := by
  have avoid (c : Nat) (hc : c=1 ∨ c=2 ∨ c=3 ∨ c=7) : ¬p ∣ c := by
    intro h
    have le := Nat.le_of_dvd (show 0<c by omega) h
    have pp := prime.1
    have eq : p=5 := by omega
    subst p
    rcases hc with rfl|rfl|rfl|rfl <;> revert h <;> decide
  have xy (x : p ∣ 5+6*k) (y : p ∣ 3+6*k) : False := by
    exact avoid 2 (by decide) ((show (5+6*k)-(3+6*k)=2 by omega) ▸ Nat.dvd_sub x y)
  have xz (x : p ∣ 5+6*k) (z : p ∣ 1+4*k) : False := by
    have v := Nat.dvd_sub (Nat.dvd_mul_left_of_dvd x 2) (Nat.dvd_mul_left_of_dvd z 3)
    exact avoid 7 (by decide) ((show 2*(5+6*k)-3*(1+4*k)=7 by omega) ▸ v)
  have xw (x : p ∣ 5+6*k) (w : p ∣ 2+3*k) : False := by
    have v := Nat.dvd_sub x (Nat.dvd_mul_left_of_dvd w 2)
    exact avoid 1 (by decide) ((show (5+6*k)-2*(2+3*k)=1 by omega) ▸ v)
  have yz (y : p ∣ 3+6*k) (z : p ∣ 1+4*k) : False := by
    have v := Nat.dvd_sub (Nat.dvd_mul_left_of_dvd y 2) (Nat.dvd_mul_left_of_dvd z 3)
    exact avoid 3 (by decide) ((show 2*(3+6*k)-3*(1+4*k)=3 by omega) ▸ v)
  have yw (y : p ∣ 3+6*k) (w : p ∣ 2+3*k) : False := by
    have v := Nat.dvd_sub (Nat.dvd_mul_left_of_dvd w 2) y
    exact avoid 1 (by decide) ((show 2*(2+3*k)-(3+6*k)=1 by omega) ▸ v)
  by_cases x : p ∣ 5+6*k
  · exact Or.inr (Or.inr ⟨xy x, xz x, xw x⟩)
  by_cases y : p ∣ 3+6*k
  · exact Or.inr (Or.inl ⟨x,yz y,yw y⟩)
  exact Or.inl ⟨x,y⟩

private theorem hp_of_dvd_three {p : Nat} (hp : Prime p) (odd : p%2=1) (d : p ∣ 3) : p=3 := by
  have := Nat.le_of_dvd (by decide : 0<3) d
  have := hp.1
  omega

theorem uniform_every_parameter (p q a b j : Nat) (hp : Prime p) (hq : Prime q)
    (op : p%2=1) (oq : q%2=1) (p3 : p≠3) (q3 : q≠3) (p7 : p≠7) (q7 : q≠7) :
    UniformFamily (p^a*q^b) j (Nat.mul_pos (Nat.pow_pos (by have := hp.1; omega))
      (Nat.pow_pos (by have := hq.1; omega))) := by
  let m := p^a*q^b
  have odd : m%2=1 := by dsimp [m]; rw [Nat.mul_mod,odd_power p a op,odd_power q b oq]
  have cop (v : Nat) (h : ¬p ∣ v) (h' : ¬q ∣ v) : Nat.Coprime m v :=
    ((coprime_of_nondivisor hp h).pow_left a).mul_left ((coprime_of_nondivisor hq h').pow_left b)
  let k := j/2
  by_cases even : j%2=0
  · have h := QuaternionConstantTours.uniform_family m k odd (cop 3 (fun d => p3 ((hp_of_dvd_three hp op d))) (fun d => q3 (hp_of_dvd_three hq oq d)))
    simpa only [show 2*k=j by dsimp [k]; omega] using h
  have je : 2*k+1=j := by dsimp [k]; omega
  have P := disjoint p k hp op p3 p7
  have Q := disjoint q k hq oq q3 q7
  have decision : ∃ i : Fin 3,good p k i ∧ good q k i := by
    rcases P with ⟨p0,p1⟩|⟨p0,p2⟩|⟨p1,p2⟩ <;>
      rcases Q with ⟨q0,q1⟩|⟨q0,q2⟩|⟨q1,q2⟩ <;>
      first | exact ⟨0,p0,q0⟩ | exact ⟨1,p1,q1⟩ | exact ⟨2,p2,q2⟩
  obtain ⟨i,hi,hj⟩ := decision
  rcases (by decide : ∀ i : Fin 3,i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · simpa only [je] using QuaternionOddIntegration.odd_quaternion_uniform_family m k (by omega) odd (cop _ hi hj)
  · apply QuaternionOddThree.odd_three_uniform_family m j odd (by omega)
    simpa only [show 3*j=3+6*k by omega] using cop (3+6*k) hi hj
  · change ¬p ∣ 1+4*k ∧ ¬p ∣ 2+3*k at hi
    change ¬q ∣ 1+4*k ∧ ¬q ∣ 2+3*k at hj
    simpa only [je] using QuaternionUnitTours.odd_uniform_family m k odd (cop _ hi.1 hj.1) (cop _ hi.2 hj.2)

#print axioms uniform_every_parameter
end GillibertFairTraversal.QuaternionOddPrimePair