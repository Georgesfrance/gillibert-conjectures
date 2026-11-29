import FairPairedQuaternionTwelveZeroC6
import FairPairedQuaternionTwelveSixC6
import FairPairedQuaternionTwiceThreeNonzero
import FairPairedQuaternionTwicePrimeEven
import FairPairedQuaternionEvenSixE3
import FairPairedQuaternionEvenSixAlternateSeed
import FairPairedQuaternionEvenMUniformFamily
import FairPairedQuaternionEvenTwoThreeUniform

namespace GillibertFairTraversal.QuaternionTwiceThreeSix
open PairedPrimeRouting PairedPhysicalLift CyclicLift QuaternionPrimitive QuaternionEvenIntegration
set_option linter.unusedSimpArgs false

theorem weights (m d : Nat) (hm3 : 6≤m) (hd : d≤2*m) (phase alt : Bool) :
    let u := if alt then 10*m else 2*m+3
    let v := if phase then 14*m+2 else 14*m+1
    let F := 12*m+2-3*d
    let a := F*u
    let b := F*v
    let z := if alt then (if phase then 72*m*m+30*m-8 else 72*m*m-48*m-4) else (if phase then 48*m*m-4*m+19 else 48*m*m-22*m-1)
    let EA := if alt then 10*m+1 else 14*m-1
    let EB := if alt then 18*m-3 else 18*m-2
    let EC := if alt then 20*m+1 else 16*m+2
    let K := a*(if phase then 22*m-2 else 22*m)+b*EA+z*(18*m)+z*(18*m-d)
    0<a ∧ 0<b ∧ 0<z ∧ 0<K ∧
      a*(if phase then 18*m+5 else 18*m)+b*EB+z*(12*m+d-1)+z*(12*m+d-1)=K ∧
      a*(if phase then 8*m-4 else 8*m-1)+b*EC+z*(18*m-d)+z*(18*m)=K := by
  have hsq : m≤m*m := Nat.le_mul_self m
  have h48 : 48*m*m=48*(m*m) := Nat.mul_assoc _ _ _
  have h72 : 72*m*m=72*(m*m) := Nat.mul_assoc _ _ _
  dsimp only
  cases phase <;> cases alt <;> simp only [Bool.false_eq_true,if_false,if_true]
  all_goals
    have hp : 0<(12*m+2-3*d)*(2*m+3)*(22*m-2) := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have hp' : 0<(12*m+2-3*d)*(10*m)*(22*m-2) := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have hpa : 0<(12*m+2-3*d)*(2*m+3)*(22*m) := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have hpb : 0<(12*m+2-3*d)*(10*m)*(22*m) := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    refine ⟨Nat.mul_pos (by omega) (by omega),Nat.mul_pos (by omega) (by omega),by omega,by omega,?_,?_⟩
  all_goals
    apply Int.ofNat_inj.mp
    simp only [Int.natCast_add,Int.natCast_mul,
      Int.natCast_sub (show 3*d≤12*m+2 by omega),
      Int.natCast_sub (show 1≤22*m by omega),Int.natCast_sub (show 1≤14*m by omega),
      Int.natCast_sub (show d≤18*m by omega),Int.natCast_sub (show 1≤12*m+d by omega),
      Int.natCast_sub (show 2≤8*m by omega),Int.natCast_sub (show 2≤18*m by omega),
      Int.natCast_sub (show 3≤18*m by omega),Int.natCast_sub (show 22*m≤48*m*m by omega),
      Int.natCast_sub (show 48*m≤72*m*m by omega),Int.natCast_sub (show 4≤72*m*m-48*m by omega),
      Int.natCast_sub (show 2≤22*m by omega),Int.natCast_sub (show 4≤8*m by omega),
      Int.natCast_sub (show 1≤8*m by omega),Int.natCast_sub (show 8≤72*m*m+30*m by omega),
      Int.natCast_sub (show 4*m≤48*m*m by omega),Int.natCast_sub (show 1≤48*m*m-22*m by omega),
      Int.natCast_add,Int.natCast_mul,Int.natCast_one]
    grind

theorem family_of_upper_seeds (m j : Nat) (hm : 0<m) (hm3 : 6≤m) (heven : m%2=0)
    (phase alt : Bool) (wC wE : List (Fin 3))
    (Cseed : SeedProfile m j hm wC (if phase then 22*m-2 else 22*m) (if phase then 18*m+5 else 18*m) (if phase then 8*m-4 else 8*m-1))
    (Eseed : SeedProfile m j hm wE (if alt then 10*m+1 else 14*m-1)
      (if alt then 18*m-3 else 18*m-2) (if alt then 20*m+1 else 16*m+2)) : UniformFamily m j hm := by
  let d := Nat.gcd (2*m) (2+3*j)
  have hd : d≤2*m := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
  have hB := QuaternionEvenIntegration.quaternion_low_seed m j (by omega) (by omega) false
  have hM := QuaternionEvenIntegration.quaternion_low_seed m j (by omega) (by omega) true
  dsimp only at hB hM
  have Bseed : QuaternionPrimitive.SeedProfile m j (by omega) (typedB m j false)
      (18*m) (12*m+d-1) (18*m-d) := by
    simpa only [if_false,Bool.false_eq_true,show 18*m=18*m by omega,
      show 12*m+d-1=12*m+d-1 by rfl] using hB
  have Mseed : QuaternionPrimitive.SeedProfile m j (by omega) (typedB m j true)
      (18*m-d) (12*m+d-1) (18*m) := by
    simpa only [if_true,show 18*m=18*m by omega,show 12*m+d-1=12*m+d-1 by rfl] using hM
  let u := if alt then 10*m else 2*m+3
  let v := if phase then 14*m+2 else 14*m+1
  let F := 12*m+2-3*d
  let a := F*u
  let b := F*v
  let z := if alt then (if phase then 72*m*m+30*m-8 else 72*m*m-48*m-4) else (if phase then 48*m*m-4*m+19 else 48*m*m-22*m-1)
  let EA := if alt then 10*m+1 else 14*m-1
  let EB := if alt then 18*m-3 else 18*m-2
  let EC := if alt then 20*m+1 else 16*m+2
  let K := a*(if phase then 22*m-2 else 22*m)+b*EA+z*(18*m)+z*(18*m-d)
  let family : List (Nat × List (Fin 3)) :=
    [(a,wC),(b,wE),(z,typedB m j false),(z,typedB m j true)]
  have mix := weights m d hm3 hd phase alt
  change 0<a ∧ 0<b ∧ 0<z ∧ 0<K ∧ _=K ∧ _=K at mix
  have balanced (c : Fin 3) : (family.map (fun z => z.1*z.2.count c)).sum=K := by
    have cases : c=0 ∨ c=1 ∨ c=2 := by
      rcases (show c.val=0 ∨ c.val=1 ∨ c.val=2 by omega) with h|h|h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    rcases cases with rfl|rfl|rfl
    all_goals simp only [family,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
      Cseed.2.1,Cseed.2.2.1,Cseed.2.2.2,Eseed.2.1,Eseed.2.2.1,Eseed.2.2.2,
      Bseed.2.1,Bseed.2.2.1,Bseed.2.2.2,Mseed.2.1,Mseed.2.2.1,Mseed.2.2.2,←Nat.add_assoc]
    · rfl
    · exact mix.2.2.2.2.1
    · exact mix.2.2.2.2.2
  have full := quaternion_family_incidence m j (by omega) family K balanced (by
    intro z hz
    simp only [family,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact Cseed.1
    · exact Eseed.1
    · exact Bseed.1
    · exact Mseed.1)
  refine ⟨family,2*K,by have := mix.2.2.2.1; omega,by simp [family],?_,full.1,full.2⟩
  intro z hz
  simp only [family,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact mix.1
  · exact mix.2.1
  · exact mix.2.2.1
  · exact mix.2.2.1


private theorem coprime_odd_three_power (e u : Nat) (hodd : u%2=1) (hthree : u%3≠0) :
    Nat.Coprime (2*3^e) u := by
  have h2 : Nat.Coprime 2 u := by change Nat.gcd 2 u=1;rw [Nat.gcd_rec,hodd];simp
  have h3 : Nat.Coprime 3 u := by
    change Nat.gcd 3 u=1
    rw [Nat.gcd_rec]
    rcases (show u%3=1 ∨ u%3=2 by omega) with h|h <;> rw [h] <;> decide
  exact Nat.coprime_mul_iff_left.mpr ⟨h2,h3.pow_left e⟩

theorem uniform_for_multiple_six (e k : Nat) :
    UniformFamily (6*3^e) (6*k) (by have := Nat.pow_pos (by decide : 0<3) (n:=e);omega) := by
  let L := 3^e
  have hL : 0<L := Nat.pow_pos (by decide)
  have odd : L%2=1 := QuaternionTwiceThreeNonzero.three_power_odd e
  have all (phase : Bool) (hphase : (6*k)%12=(if phase then 6 else 0)) : UniformFamily (6*L) (6*k) (by omega) := by
    let wC := if phase then QuaternionTwelveSixC6.word L else QuaternionTwelveZeroC6.word L
    have Cseed : SeedProfile (6*L) (6*k) (by omega) wC
        (if phase then 22*(6*L)-2 else 22*(6*L))
        (if phase then 18*(6*L)+5 else 18*(6*L))
        (if phase then 8*(6*L)-4 else 8*(6*L)-1) := by
      cases phase
      · simpa only [wC,Bool.false_eq_true,if_false,show 22*(6*L)=132*L by omega,
          show 18*(6*L)=108*L by omega,show 8*(6*L)=48*L by omega] using
          QuaternionTwelveZeroC6.quaternion_C6_seed L (6*k) hL odd hphase
      · simpa only [wC,if_true,show 22*(6*L)=132*L by omega,
          show 18*(6*L)=108*L by omega,show 8*(6*L)=48*L by omega] using
          QuaternionTwelveSixC6.quaternion_C6_seed L (6*k) hL odd hphase
    by_cases hE : (1+16*k)%3≠0
    · have hc : Nat.Coprime (2*L) (1+16*k) := coprime_odd_three_power e _ (by omega) hE
      have Eseed : SeedProfile (6*L) (6*k) (by omega) (QuaternionEvenSixE3.word (2*L))
          (14*(6*L)-1) (18*(6*L)-2) (16*(6*L)+2) := by
        simpa only [show 3*(2*L)=6*L by omega,show 42*(2*L)=14*(6*L) by omega,
          show 54*(2*L)=18*(6*L) by omega,show 48*(2*L)=16*(6*L) by omega] using
          QuaternionEvenSixE3.quaternion_E3_seed (2*L) k (by omega) (by omega) hc
      exact family_of_upper_seeds (6*L) (6*k) (by omega) (by omega) (by omega) phase false _ _ Cseed Eseed
    · have hc : Nat.Coprime (2*L) (1+20*k) := coprime_odd_three_power e _ (by omega) (by omega)
      have Eseed : SeedProfile (6*L) (6*k) (by omega) (QuaternionEvenSixAlternate.word (2*L))
          (10*(6*L)+1) (18*(6*L)-3) (20*(6*L)+1) := by
        simpa only [show 3*(2*L)=6*L by omega,show 30*(2*L)=10*(6*L) by omega,
          show 54*(2*L)=18*(6*L) by omega,show 60*(2*L)=20*(6*L) by omega] using
          QuaternionEvenSixAlternate.quaternion_alternate_seed (2*L) k (by omega) (by omega) hc
      exact family_of_upper_seeds (6*L) (6*k) (by omega) (by omega) (by omega) phase true _ _ Cseed Eseed
  rcases (show (6*k)%12=0 ∨ (6*k)%12=6 by omega) with h|h
  · exact all false h
  · exact all true h

theorem uniform_all_even (e j : Nat) (hj : j%2=0) :
    UniformFamily (2*3^e) j (by have := Nat.pow_pos (by decide : 0<3) (n:=e);omega) := by
  cases e with
  | zero =>
    exact QuaternionTwicePrimeEven.uniform_of_coprime_voltages 1 j (by decide) (by decide) (by decide) hj
      (Or.inl (by change Nat.gcd 1 (3+8*j)=1;simp))
  | succ n =>
    have he : 2*3^(n+1)=6*3^n := by rw [Nat.pow_succ];grind
    by_cases h3 : j%3=0
    · have hj6 : j=6*(j/6) := by omega
      simpa only [←he,←hj6] using uniform_for_multiple_six n (j/6)
    · simpa only [←he] using QuaternionTwiceThreeNonzero.uniform_family n j hj h3

theorem uniform_of_twice_prime_power_all_even (p e j : Nat)
    (hp : 1<p ∧ ∀ d,d∣p → d=1 ∨ d=p) (hodd : p%2=1) (hj : j%2=0) :
    UniformFamily (2*p^e) j (by have : 0<p^e := Nat.pow_pos (show 0<p by omega);omega) := by
  by_cases h3 : p=3
  · subst p
    exact uniform_all_even e j hj
  · exact QuaternionTwicePrimeEven.uniform_of_twice_prime_power p e j hp hodd h3 hj

#print axioms uniform_for_multiple_six
#print axioms uniform_all_even
#print axioms uniform_of_twice_prime_power_all_even
#print axioms weights
#print axioms family_of_upper_seeds
end GillibertFairTraversal.QuaternionTwiceThreeSix
