import FairPairedQuaternionEvenSixC3
import FairPairedQuaternionEvenSixE3
import FairPairedQuaternionEvenSixAlternateSeed
import FairPairedQuaternionEvenMUniformFamily
import FairPairedQuaternionEvenTwoThreeUniform

namespace GillibertFairTraversal.QuaternionEvenSixUniform
open PairedPrimeRouting PairedPhysicalLift CyclicLift QuaternionPrimitive QuaternionEvenIntegration
set_option linter.unusedSimpArgs false

theorem weights (m d : Nat) (hm3 : 3≤m) (hd : d≤2*m) (alt : Bool) :
    let u := if alt then 10*m else 2*m+3
    let v := 14*m+1
    let F := 12*m+2-3*d
    let a := F*u
    let b := F*v
    let z := if alt then 72*m*m-18*m-4 else 48*m*m-16*m+8
    let EA := if alt then 10*m+1 else 14*m-1
    let EB := if alt then 18*m-3 else 18*m-2
    let EC := if alt then 20*m+1 else 16*m+2
    let K := a*(22*m-1)+b*EA+z*(18*m)+z*(18*m-d)
    0<a ∧ 0<b ∧ 0<z ∧ 0<K ∧
      a*(18*m+2)+b*EB+z*(12*m+d-1)+z*(12*m+d-1)=K ∧
      a*(8*m-2)+b*EC+z*(18*m-d)+z*(18*m)=K := by
  have hsq : m≤m*m := Nat.le_mul_self m
  have h48 : 48*m*m=48*(m*m) := Nat.mul_assoc _ _ _
  have h72 : 72*m*m=72*(m*m) := Nat.mul_assoc _ _ _
  dsimp only
  cases alt <;> simp only [Bool.false_eq_true,if_false,if_true]
  all_goals
    have hp : 0<(12*m+2-3*d)*(2*m+3)*(22*m-1) := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have hp' : 0<(12*m+2-3*d)*(10*m)*(22*m-1) := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    refine ⟨Nat.mul_pos (by omega) (by omega),Nat.mul_pos (by omega) (by omega),by omega,by omega,?_,?_⟩
  all_goals
    apply Int.ofNat_inj.mp
    simp only [Int.natCast_add,Int.natCast_mul,
      Int.natCast_sub (show 3*d≤12*m+2 by omega),
      Int.natCast_sub (show 1≤22*m by omega),Int.natCast_sub (show 1≤14*m by omega),
      Int.natCast_sub (show d≤18*m by omega),Int.natCast_sub (show 1≤12*m+d by omega),
      Int.natCast_sub (show 2≤8*m by omega),Int.natCast_sub (show 2≤18*m by omega),
      Int.natCast_sub (show 3≤18*m by omega),Int.natCast_sub (show 16*m≤48*m*m by omega),
      Int.natCast_sub (show 18*m≤72*m*m by omega),Int.natCast_sub (show 4≤72*m*m-18*m by omega),
      Int.natCast_add,Int.natCast_mul,Int.natCast_one]
    grind

theorem family_of_upper_seeds (m j : Nat) (hm : 0<m) (hm3 : 3≤m) (heven : m%2=0)
    (alt : Bool) (wC wE : List (Fin 3))
    (Cseed : SeedProfile m j hm wC (22*m-1) (18*m+2) (8*m-2))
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
  let v := 14*m+1
  let F := 12*m+2-3*d
  let a := F*u
  let b := F*v
  let z := if alt then 72*m*m-18*m-4 else 48*m*m-16*m+8
  let EA := if alt then 10*m+1 else 14*m-1
  let EB := if alt then 18*m-3 else 18*m-2
  let EC := if alt then 20*m+1 else 16*m+2
  let K := a*(22*m-1)+b*EA+z*(18*m)+z*(18*m-d)
  let family : List (Nat × List (Fin 3)) :=
    [(a,wC),(b,wE),(z,typedB m j false),(z,typedB m j true)]
  have mix := weights m d hm3 hd alt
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

theorem coprime_two_three (r s u : Nat) (hodd : u%2=1) (hthree : u%3≠0) :
    Nat.Coprime (2^(r+2)*3^s) u := by
  have h2 : Nat.Coprime 2 u := by
    change Nat.gcd 2 u=1
    rw [Nat.gcd_rec,hodd]
    simp
  have h3 : Nat.Coprime 3 u := by
    change Nat.gcd 3 u=1
    rw [Nat.gcd_rec]
    rcases (show u%3=1 ∨ u%3=2 by omega) with h|h <;> rw [h] <;> decide
  exact (h2.pow_left _).mul_left (h3.pow_left _)

theorem uniform_for_multiple_six (r s k : Nat) :
    QuaternionPrimitive.UniformFamily (QuaternionTwoThree.size r s) (6*k) (QuaternionTwoThree.size_pos r s) := by
  let L := 2^(r+2)*3^s
  have hL : 0<L := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hfour : L%4=0 := by
    have e : L=4*(2^r*3^s) := by dsimp only [L];simp only [Nat.pow_succ];grind
    omega
  have size : QuaternionTwoThree.size r s=3*L := by
    dsimp only [QuaternionTwoThree.size,L]
    rw [Nat.pow_succ]
    grind
  have Cseed : SeedProfile (3*L) (6*k) (by omega) (QuaternionEvenSixC3.word L)
      (22*(3*L)-1) (18*(3*L)+2) (8*(3*L)-2) := by
    simpa only [show 22*(3*L)=66*L by omega,show 18*(3*L)=54*L by omega,
      show 8*(3*L)=24*L by omega] using QuaternionEvenSixC3.quaternion_C3_seed L (6*k) hL hfour (by omega)
  by_cases hE : (1+16*k)%3≠0
  · have hc : Nat.Coprime L (1+16*k) := coprime_two_three r s _ (by omega) hE
    have Eseed : SeedProfile (3*L) (6*k) (by omega) (QuaternionEvenSixE3.word L)
        (14*(3*L)-1) (18*(3*L)-2) (16*(3*L)+2) := by
      simpa only [show 14*(3*L)=42*L by omega,show 18*(3*L)=54*L by omega,
        show 16*(3*L)=48*L by omega] using QuaternionEvenSixE3.quaternion_E3_seed L k hL (by omega) hc
    have res := family_of_upper_seeds (3*L) (6*k) (by omega) (by omega) (by omega) false _ _ Cseed Eseed
    simpa only [←size] using res
  · have hc : Nat.Coprime L (1+20*k) := coprime_two_three r s _ (by omega) (by omega)
    have Eseed : SeedProfile (3*L) (6*k) (by omega) (QuaternionEvenSixAlternate.word L)
        (10*(3*L)+1) (18*(3*L)-3) (20*(3*L)+1) := by
      simpa only [show 10*(3*L)=30*L by omega,show 18*(3*L)=54*L by omega,
        show 20*(3*L)=60*L by omega] using QuaternionEvenSixAlternate.quaternion_alternate_seed L k hL (by omega) hc
    have res := family_of_upper_seeds (3*L) (6*k) (by omega) (by omega) (by omega) true _ _ Cseed Eseed
    simpa only [←size] using res

theorem uniform_all_even (r s j : Nat) (heven : j%2=0) :
    QuaternionPrimitive.UniformFamily (QuaternionTwoThree.size r s) j (QuaternionTwoThree.size_pos r s) := by
  by_cases h3 : j%3=0
  · have he : j=6*(j/6) := by omega
    simpa only [←he] using uniform_for_multiple_six r s (j/6)
  · exact QuaternionEvenTwoThreeTours.uniform_family r s j heven h3

#print axioms uniform_for_multiple_six
#print axioms uniform_all_even
#print axioms weights
#print axioms family_of_upper_seeds
end GillibertFairTraversal.QuaternionEvenSixUniform
