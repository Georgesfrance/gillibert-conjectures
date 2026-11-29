import FairPairedQuaternionZeroC2Family
import FairPairedQuaternionZeroC3
import FairPairedQuaternionZeroC6
import FairPairedQuaternionZeroE3

namespace GillibertFairTraversal.QuaternionZeroFinal
open PairedPrimeRouting PairedPhysicalLift CyclicLift QuaternionPrimitive QuaternionEvenIntegration

theorem zero_mix (m : Nat) (hm3 : 3≤m) (eps : Nat) (heps : eps≤1) :
    let a := (2*m+3)*(12*m-4)
    let b := (14*m+1)*(12*m-4)
    let z := 48*m*m+eps*(6*m+9)-(22*m+1)
    let K := a*(22*m-eps)+b*(14*m-1)+z*(18*m)+z*(18*m-2)
    0<a ∧ 0<b ∧ 0<z ∧ 0<K ∧
      a*(18*m+2*eps)+b*(18*m-2)+z*(12*m+1)+z*(12*m+1)=K ∧
      a*(8*m-(1+eps))+b*(16*m+2)+z*(18*m-2)+z*(18*m)=K := by
  dsimp only
  have hsq : m≤m*m := by exact Nat.le_mul_self m
  have hmul : 48*m*m=48*(m*m) := Nat.mul_assoc _ _ _
  have hz : 22*m+1≤48*m*m+eps*(6*m+9) := by omega
  have hp : 0<((2*m+3)*(12*m-4))*(22*m-eps) := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  refine ⟨Nat.mul_pos (by omega) (by omega),Nat.mul_pos (by omega) (by omega),by omega,by omega,?_,?_⟩
  all_goals
    apply Int.ofNat_inj.mp
    simp only [Int.natCast_add,Int.natCast_mul,
      Int.natCast_sub (show 4≤12*m by omega),Int.natCast_sub hz,
      Int.natCast_sub (show eps≤22*m by omega),Int.natCast_sub (show 1≤14*m by omega),
      Int.natCast_sub (show 2≤18*m by omega),Int.natCast_sub (show 1+eps≤8*m by omega),
      Int.natCast_add,Int.natCast_mul,Int.natCast_one]
    grind

theorem family_of_upper_seeds (m : Nat) (hm : 0<m) (hm3 : 3≤m) (heven : m%2=0)
    (eps : Nat) (heps : eps≤1) (wC wE : List (Fin 3))
    (Cseed : SeedProfile m 0 hm wC (22*m-eps) (18*m+2*eps) (8*m-(1+eps)))
    (Eseed : SeedProfile m 0 hm wE (14*m-1) (18*m-2) (16*m+2)) : UniformFamily m 0 hm := by
  have hB := QuaternionEvenIntegration.quaternion_low_seed m 0 (by omega) (by omega) false
  have hM := QuaternionEvenIntegration.quaternion_low_seed m 0 (by omega) (by omega) true
  have hd : Nat.gcd (2*m) (2+3*0)=2 := by
    change Nat.gcd (2*m) 2=2
    exact Nat.gcd_eq_right (by exact ⟨m,rfl⟩)
  dsimp only at hB hM
  rw [hd] at hB hM
  have Bseed : QuaternionPrimitive.SeedProfile m 0 (by omega) (typedB m 0 false)
      (18*m) (12*m+1) (18*m-2) := by
    simpa only [if_false,Bool.false_eq_true,show 18*m=18*m by omega,
      show 12*m+2-1=12*m+1 by omega] using hB
  have Mseed : QuaternionPrimitive.SeedProfile m 0 (by omega) (typedB m 0 true)
      (18*m-2) (12*m+1) (18*m) := by
    simpa only [if_true,show 18*m=18*m by omega,show 12*m+2-1=12*m+1 by omega] using hM
  let a := (2*m+3)*(12*m-4)
  let b := (14*m+1)*(12*m-4)
  let z := 48*m*m+eps*(6*m+9)-(22*m+1)
  let K := a*(22*m-eps)+b*(14*m-1)+z*(18*m)+z*(18*m-2)
  let family : List (Nat × List (Fin 3)) :=
    [(a,wC),(b,wE),(z,typedB m 0 false),(z,typedB m 0 true)]
  have mix := zero_mix m hm3 eps heps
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
  have full := quaternion_family_incidence m 0 (by omega) family K balanced (by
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

theorem three_component_zero_family (L : Nat) (hL : 0<L) (four : L%4=0) :
    UniformFamily (3*L) 0 (by omega) := by
  have Cseed : SeedProfile (3*L) 0 (by omega) (QuaternionZeroC3.word L)
      (22*(3*L)-1) (18*(3*L)+2*1) (8*(3*L)-(1+1)) := by
    simpa only [show 22*(3*L)=66*L by omega,show 18*(3*L)=54*L by omega,
      show 8*(3*L)=24*L by omega] using QuaternionZeroC3.quaternion_C3_seed L hL four
  have Eseed : SeedProfile (3*L) 0 (by omega) (QuaternionZeroE3.word L)
      (14*(3*L)-1) (18*(3*L)-2) (16*(3*L)+2) := by
    simpa only [show 14*(3*L)=42*L by omega,show 18*(3*L)=54*L by omega,
      show 16*(3*L)=48*L by omega] using QuaternionZeroE3.quaternion_E3_seed L hL (by omega)
  exact family_of_upper_seeds (3*L) (by omega) (by omega) (by omega) 1 (by decide) _ _ Cseed Eseed

theorem six_component_zero_family (L : Nat) (hL : 0<L) (odd : L%2=1) :
    UniformFamily (6*L) 0 (by omega) := by
  have Cseed : SeedProfile (6*L) 0 (by omega) (QuaternionZeroC6.word L)
      (22*(6*L)-0) (18*(6*L)+2*0) (8*(6*L)-(1+0)) := by
    simpa only [show 22*(6*L)=132*L by omega,show 18*(6*L)=108*L by omega,
      show 8*(6*L)=48*L by omega,Nat.sub_zero,Nat.mul_zero,Nat.add_zero] using QuaternionZeroC6.quaternion_C6_seed L hL odd
  have Eseed : SeedProfile (6*L) 0 (by omega) (QuaternionZeroE3.word (2*L))
      (14*(6*L)-1) (18*(6*L)-2) (16*(6*L)+2) := by
    simpa only [show 3*(2*L)=6*L by omega,show 42*(2*L)=14*(6*L) by omega,
      show 54*(2*L)=18*(6*L) by omega,show 48*(2*L)=16*(6*L) by omega] using
      QuaternionZeroE3.quaternion_E3_seed (2*L) (by omega) (by omega)
  exact family_of_upper_seeds (6*L) (by omega) (by omega) (by omega) 0 (by decide) _ _ Cseed Eseed

theorem even_m_zero_quaternion_uniform_family (m : Nat) (hm : 0<m) (heven : m%2=0) :
    UniformFamily m 0 hm := by
  by_cases h3 : m%3=0
  · rcases (show m%12=0 ∨ m%12=6 by omega) with hzero|hsix
    · have he : m=3*(m/3) := by omega
      have res := three_component_zero_family (m/3) (by omega) (by omega)
      simpa only [←he] using res
    · have he : m=6*(m/6) := by omega
      have res := six_component_zero_family (m/6) (by omega) (by omega)
      simpa only [←he] using res
  · have hc : Nat.Coprime m 3 := by
      change Nat.gcd m 3=1
      rw [Nat.gcd_comm,Nat.gcd_rec]
      rcases (show m%3=1 ∨ m%3=2 by omega) with h|h <;> rw [h] <;> decide
    exact QuaternionZeroC2.even_m_zero_quaternion_uniform_family_of_coprime_three m hm heven hc

#print axioms family_of_upper_seeds
#print axioms three_component_zero_family
#print axioms six_component_zero_family
#print axioms even_m_zero_quaternion_uniform_family
end GillibertFairTraversal.QuaternionZeroFinal
