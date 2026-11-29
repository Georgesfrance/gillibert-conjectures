import FairPairedQuaternionTwiceMix

namespace GillibertFairTraversal.QuaternionTwicePrimeEven
open PairedPrimeRouting PairedPhysicalLift CyclicLift QuaternionPrimitive QuaternionEvenIntegration

theorem uniform_of_coprime_voltages (L j : Nat) (hL : 0<L) (odd : L%2=1)
    (hc3 : Nat.Coprime L 3) (hj : j%2=0)
    (hu : Nat.Coprime L (3+8*j) ∨ Nat.Coprime L (3+10*j)) :
    UniformFamily (2*L) j (by omega) := by
  have all (b : Bool) (hphase : j%4=QuaternionEvenC2.phase b) : UniformFamily (2*L) j (by omega) := by
    have Cseed : SeedProfile (2*L) j (by omega) (QuaternionEvenC2.word L b)
        (22*(2*L)-1) (if b then 18*(2*L)-1 else 18*(2*L)+1)
        (if b then 8*(2*L)+1 else 8*(2*L)-1) := by
      simpa only [show 22*(2*L)=44*L by omega,show 18*(2*L)=36*L by omega,
        show 8*(2*L)=16*L by omega] using QuaternionEvenC2.quaternion_C2_seed L j hL odd hc3 b hphase hj
    rcases hu with hu|hu
    · have h2 : Nat.Coprime 2 (3+8*j) := by
        change Nat.gcd 2 (3+8*j)=1
        rw [Nat.gcd_rec,show (3+8*j)%2=1 by omega]
        decide
      have Eseed := QuaternionSplitBase.quaternion_E_seed (2*L) j (by omega) (by omega)
        (Nat.coprime_mul_iff_left.mpr ⟨h2,hu⟩)
      exact QuaternionTwiceMix.family_of_upper_seeds (2*L) j (by omega) (by omega) (by omega) b false _ _ Cseed Eseed
    · have h2 : Nat.Coprime 2 (3+10*j) := by
        change Nat.gcd 2 (3+10*j)=1
        rw [Nat.gcd_rec,show (3+10*j)%2=1 by omega]
        decide
      have Eseed := QuaternionTwiceUpper.alternate_seed (2*L) j (by omega) (by omega) hj
        (Nat.coprime_mul_iff_left.mpr ⟨h2,hu⟩)
      exact QuaternionTwiceMix.family_of_upper_seeds (2*L) j (by omega) (by omega) (by omega) b true _ _ Cseed Eseed
  rcases (show j%4=0 ∨ j%4=2 by omega) with h|h
  · exact all false h
  · exact all true h

private theorem coprime_of_nondivisor {p n : Nat}
    (hp : 1<p ∧ ∀ d,d∣p → d=1 ∨ d=p) (h : ¬p∣n) : Nat.Coprime p n := by
  rcases hp.2 _ (Nat.gcd_dvd_left p n) with h1|he
  · exact h1
  · exact False.elim (h (he ▸ Nat.gcd_dvd_right p n))

theorem uniform_of_twice_prime_power (p e j : Nat)
    (hp : 1<p ∧ ∀ d,d∣p → d=1 ∨ d=p) (hodd : p%2=1) (hthree : p≠3) (hj : j%2=0) :
    UniformFamily (2*p^e) j (by have : 0<p^e := Nat.pow_pos (show 0<p by omega); omega) := by
  have ho : p^e%2=1 := by
    induction e with
    | zero => rfl
    | succ n ih => rw [Nat.pow_succ,Nat.mul_mod,ih,hodd]
  have hL : 0<p^e := Nat.pow_pos (by omega)
  have hnot : ¬p∣3 := by
    intro h
    have hle := Nat.le_of_dvd (by decide : 0<3) h
    have := hp.1
    omega
  have hc3 : Nat.Coprime (p^e) 3 := (coprime_of_nondivisor hp hnot).pow_left e
  have alt : Nat.Coprime (p^e) (3+8*j) ∨ Nat.Coprime (p^e) (3+10*j) := by
    by_cases h : p∣3+8*j
    · right
      apply Nat.Coprime.pow_left
      apply coprime_of_nondivisor hp
      intro h'
      have a := Nat.dvd_mul_left_of_dvd h 5
      have b := Nat.dvd_mul_left_of_dvd h' 4
      have hc : p∣3 := (show 5*(3+8*j)-4*(3+10*j)=3 by omega) ▸ Nat.dvd_sub a b
      exact hnot hc
    · exact Or.inl ((coprime_of_nondivisor hp h).pow_left e)
  exact uniform_of_coprime_voltages (p^e) j hL ho hc3 hj alt

#print axioms uniform_of_coprime_voltages
#print axioms uniform_of_twice_prime_power
end GillibertFairTraversal.QuaternionTwicePrimeEven
