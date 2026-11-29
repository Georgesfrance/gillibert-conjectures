import FairPairedQuaternionOddPairExceptional

namespace GillibertFairTraversal.QuaternionOddSupport
open PairedPrimeRouting QuaternionPrimitive QuaternionPrimePowers

private theorem combine (p q a b n : Nat) (hp : Prime p) (hq : Prime q)
    (x : ¬p ∣ n) (y : ¬q ∣ n) : Nat.Coprime (p^a*q^b) n :=
  ((coprime_of_nondivisor hp x).pow_left a).mul_left ((coprime_of_nondivisor hq y).pow_left b)

private theorem oriented (p q a b j : Nat) (hp : Prime p) (hq : Prime q)
    (op : p%2=1) (oq : q%2=1) (rt : p ∣ 2+3*j) (hm : 3≤p^a*q^b) :
    UniformFamily (p^a*q^b) j (by omega) := by
  by_cases q3 : q=3
  · subst q; exact three_row p a b j hp op rt hm
  have p3 : p≠3 := by rintro rfl; have := Nat.mod_eq_zero_of_dvd rt; omega
  have small {d : Nat} (hd : Prime d) (ho : d%2=1) (ne : d≠3) : ¬d ∣ 3 := by
    intro h
    have := Nat.le_of_dvd (by decide : 0<3) h
    have := hd.1
    omega
  let m := p^a*q^b
  have odd : m%2=1 := by dsimp [m]; rw [Nat.mul_mod,odd_power p a op,odd_power q b oq]
  let k := j/2
  by_cases hj : j%2=0
  · have res := QuaternionConstantTours.uniform_family m k odd
      (combine p q a b 3 hp hq (small hp op p3) (small hq oq q3))
    simpa only [show 2*k=j by dsimp [k]; omega] using res
  have je : 2*k+1=j := by dsimp [k]; omega
  have pp := hp.1
  have qq := hq.1
  have py : ¬p ∣ 3*j := by
    intro d
    have v : p ∣ 2 := (show 2+3*j-3*j=2 by omega) ▸ Nat.dvd_sub rt d
    have := Nat.le_of_dvd (by decide : 0<2) v
    omega
  by_cases ny : ¬q ∣ 3*j
  · exact QuaternionOddThree.odd_three_uniform_family m j odd (by omega)
      (combine p q a b _ hp hq py ny)
  have hy : q ∣ 3*j := Classical.byContradiction ny
  have qj : q ∣ j := (coprime_of_nondivisor hq (small hq oq q3)).dvd_of_dvd_mul_left hy
  by_cases p7 : p=7
  · subst p; exact seven_row q a b j hq oq q3 rt qj (by omega) hm
  have no7 : ¬p ∣ 7 := by
    intro h
    have le := Nat.le_of_dvd (by decide : 0<7) h
    have ex := (by decide : ∀ i : Fin 8,i.val ∣ 7 → i.val=1 ∨ i.val=7) ⟨p,by omega⟩ h
    change p=1 ∨ p=7 at ex
    omega
  have no1 {v : Nat} (hv : 1<v) : ¬v ∣ 1 := by intro d; have := Nat.eq_one_of_dvd_one d; omega
  have pz : ¬p ∣ 1+4*k := by
    intro h
    have d := Nat.dvd_sub (Nat.dvd_mul_left_of_dvd rt 2) (Nat.dvd_mul_left_of_dvd h 3)
    exact no7 ((show 2*(2+3*j)-3*(1+4*k)=7 by omega) ▸ d)
  have pw : ¬p ∣ 2+3*k := by
    intro h
    exact no1 pp ((show 2+3*j-2*(2+3*k)=1 by omega) ▸ Nat.dvd_sub rt (Nat.dvd_mul_left_of_dvd h 2))
  have qz : ¬q ∣ 1+4*k := by
    intro h
    exact no1 qq ((show 2*j-(1+4*k)=1 by omega) ▸ Nat.dvd_sub (Nat.dvd_mul_left_of_dvd qj 2) h)
  have qw : ¬q ∣ 2+3*k := by
    intro h
    exact no1 qq ((show 2*(2+3*k)-3*j=1 by omega) ▸ Nat.dvd_sub (Nat.dvd_mul_left_of_dvd h 2) hy)
  simpa only [je] using QuaternionUnitTours.odd_uniform_family m k odd
    (combine p q a b _ hp hq pz qz) (combine p q a b _ hp hq pw qw)

/-- The odd part may consist of any two prime powers with independent exponents. -/
theorem uniform_every_parameter (p q a b j : Nat) (hp : Prime p) (hq : Prime q)
    (op : p%2=1) (oq : q%2=1) :
    UniformFamily (p^a*q^b) j (Nat.mul_pos (Nat.pow_pos (by have := hp.1; omega))
      (Nat.pow_pos (by have := hq.1; omega))) := by
  let m := p^a*q^b
  have odd : m%2=1 := by dsimp [m]; rw [Nat.mul_mod,odd_power p a op,odd_power q b oq]
  have move (s t : Nat) (h : s=t) (hs : 0<s) (ht : 0<t) (F : UniformFamily t j ht) :
      UniformFamily s j hs := by subst t; exact F
  by_cases mini : m<3
  · have hm : m=1 := by omega
    apply move m (p^0) (by simpa only [Nat.pow_zero] using hm) _ _
    exact all_parameters_uniform_family p 0 j hp op
  have hm : 3≤p^a*q^b := by change 3≤m; omega
  by_cases rp : p ∣ 2+3*j
  · exact oriented p q a b j hp hq op oq rp hm
  by_cases rq : q ∣ 2+3*j
  · have eq := Nat.mul_comm (p^a) (q^b)
    have hm' : 3≤q^b*p^a := eq ▸ hm
    exact move _ _ eq _ _ (oriented q p b a j hq hp oq op rq hm')
  let k := j/2
  have cp := combine p q a b _ hp hq rp rq
  by_cases even : j%2=0
  · have eq : 2*(1+3*k)=2+3*j := by dsimp [k]; omega
    have d : 1+3*k ∣ 2+3*j := eq ▸ Nat.dvd_mul_left _ 2
    have res := even_quaternion_uniform_family m k (by omega) odd (cp.coprime_dvd_right d)
    simpa only [show 2*k=j by dsimp [k]; omega] using res
  · have je : 2*k+1=j := by dsimp [k]; omega
    have cp' : Nat.Coprime m (5+6*k) := by simpa only [show 2+3*j=5+6*k by omega] using cp
    simpa only [je] using QuaternionOddIntegration.odd_quaternion_uniform_family m k (by omega) odd cp'

#print axioms uniform_every_parameter
end GillibertFairTraversal.QuaternionOddSupport