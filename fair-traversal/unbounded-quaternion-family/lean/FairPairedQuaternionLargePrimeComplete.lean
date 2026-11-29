import FairPairedQuaternionLargePrimeUniform
import FairPairedQuaternionEvenTwoThreeUniform

namespace GillibertFairTraversal.QuaternionLargePrime
open PairedPrimeRouting PairedPhysicalLift CyclicLift QuaternionPrimitive QuaternionEvenIntegration UniformVoltage

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

private theorem high_pair (m j : Nat) (hm : 0<m) (hmeven : m%2=0)
    (Cseed : SeedProfile m j hm (openWord m (QuaternionEvenTwoThreeTours.word 0)) (20*m) (18*m-1) (10*m))
    (Eseed : SeedProfile m j hm (openWord m (QuaternionEvenTwoThreeTours.word 1)) (10*m) (18*m-1) (20*m)) :
    UniformFamily m j hm := by
  let d := Nat.gcd (2*m) (2+3*j)
  have hd : d≤2*m := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
  have Bseed : SeedProfile m j hm (typedB m j false) (18*m) (12*m+d-1) (18*m-d) := by
    simpa only [Bool.false_eq_true,if_false] using quaternion_low_seed m j hm hmeven false
  have Mseed : SeedProfile m j hm (typedB m j true) (18*m-d) (12*m+d-1) (18*m) := by
    simpa only [if_true] using quaternion_low_seed m j hm hmeven true
  let a := 12*m+2-3*d
  let b := 6*m-2
  let K := a*(20*m)+a*(10*m)+b*(18*m)+b*(18*m-d)
  let family : List (Nat × List (Fin 3)) :=
    [(a,openWord m (QuaternionEvenTwoThreeTours.word 0)),(a,openWord m (QuaternionEvenTwoThreeTours.word 1)),(b,typedB m j false),(b,typedB m j true)]
  have mix := QuaternionEvenTwoThreeTours.weights m d hm hd
  change 0<a ∧ 0<b ∧ 0<K ∧ _=K ∧ _=K at mix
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
    · exact mix.2.2.2.1
    · exact mix.2.2.2.2
  have full := quaternion_family_incidence m j (by omega) family K balanced (by
    intro z hz
    simp only [family,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact Cseed.1
    · exact Eseed.1
    · exact Bseed.1
    · exact Mseed.1)
  refine ⟨family,2*K,by have := mix.2.2.1; omega,by simp [family],?_,full.1,full.2⟩
  intro z hz
  simp only [family,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact mix.1
  · exact mix.1
  · exact mix.2.1
  · exact mix.2.1


private theorem excludes_small (p : Nat) (prime : QuaternionPrimePowers.Prime p) (hp : 3<p) :
    ¬ p∣54 ∧ ¬ p∣12 := by
  have exclude (h : p∣54 ∨ p∣12) : False := by
    have lim : p<55 := by
      rcases h with h|h
      · have := Nat.le_of_dvd (by decide : 0<54) h; omega
      · have := Nat.le_of_dvd (by decide : 0<12) h; omega
    let v : Fin 55 := ⟨p,lim⟩
    have small : ∀ q : Fin 55, 3<q.val → (q.val∣54 ∨ q.val∣12) →
        ∃ d : Fin 55, 1<d.val ∧ d.val<q.val ∧ d.val∣q.val := by decide
    obtain ⟨d,lb,ub,dvd⟩ := small v hp h
    change d.val<p at ub
    rcases prime.2 _ dvd with he|he <;> omega
  exact ⟨fun h => exclude (Or.inl h),fun h => exclude (Or.inr h)⟩

theorem all_even_parameters (p r s j : Nat) (prime : QuaternionPrimePowers.Prime p)
    (hp : 3<p) (even : j%2=0) :
    UniformFamily (size p r s) j (size_pos p r s (by omega)) := by
  let m := size p r s
  have hm : 0<m := size_pos p r s (by omega)
  have em : m=4*(p*(2^r*p^s)) := (size_eq p r s).trans (Nat.mul_assoc _ _ _)
  have onem (k : Nat) (h : ¬ p∣k) (ho : k%2=1) : Nat.Coprime m k := by
    have two : Nat.Coprime 2 k := by change Nat.gcd 2 k=1; rw [Nat.gcd_rec,ho]; simp
    exact (two.pow_left _).mul_left ((QuaternionPrimePowers.coprime_of_nondivisor prime h).pow_left _)
  by_cases bad : p∣3+8*j
  · obtain ⟨v,ev⟩ := bad
    have ev' : 3+8*(j:Int)=(p:Int)*v := by exact_mod_cast ev
    obtain ⟨no54,no12⟩ := excludes_small p prime hp
    have ha : ¬(p:Int) ∣ 6+(-2)*(j:Int) := by
      rintro ⟨t,ht⟩
      have h : (p:Int) ∣ 54 := ⟨8*t+2*v,by grind only⟩
      exact no54 (Int.natAbs_dvd_natAbs.mpr h)
    have hb : ¬(p:Int) ∣ 6+20*(j:Int) := by
      rintro ⟨t,ht⟩
      have h : (p:Int) ∣ 12 := ⟨20*v-8*t,by grind only⟩
      exact no12 (Int.natAbs_dvd_natAbs.mpr h)
    let k := fun i : Fin 2 => if i=0 then (-2:Int) else 20
    let h := fun i : Fin 2 => if i=0 then (8:Int) else 10
    have facts : ∀ i : Fin 2,
        let w := QuaternionEvenTwoThreeTours.word i
        List.ofFn (fun i => (letter48 w i).val)=digits w ∧
        profile (RowWord 1 w)=[QuaternionEvenTwoThreeTours.A i,18,QuaternionEvenTwoThreeTours.Cnt i] ∧
        (letter48 w 47).val=1 ∧ (digits w).all (· <3)=true ∧
        (digits w).foldl (traceStep true) traceOrigin=⟨0,18,k i,h i,false⟩ := by decide +revert
    have path (i : Fin 2) := seed_from_trace p r s j prime (QuaternionEvenTwoThreeTours.word i)
      _ _ _ 6 (k i) (h i) (even ▸ QuaternionEvenTwoThreeTours.chart i) (facts i).1
      (facts i).2.1 (facts i).2.2.1 (facts i).2.2.2.1 (facts i).2.2.2.2
      (by dsimp [k]; split <;> omega) (by dsimp [k]; split <;> assumption)
    exact high_pair m j hm (by omega) (path 0) (path 1)
  · have c3 := onem 3 (fun h => by have := Nat.le_of_dvd (by decide : 0<3) h; omega) (by decide)
    exact primitive_even_m_quaternion_uniform_family m j hm (by omega) even
      (zero_C_primitive_of_four_divides m hm (by omega) c3) (onem _ bad (by omega))

theorem all_parameters (p r s j : Nat) (prime : QuaternionPrimePowers.Prime p) (hp : 19<p) :
    UniformFamily (size p r s) j (size_pos p r s (by omega)) := by
  by_cases even : j%2=0
  · exact all_even_parameters p r s j prime (by omega) even
  · exact all_odd_parameters p r s j prime hp (by omega)

#print axioms all_even_parameters
#print axioms all_parameters
end GillibertFairTraversal.QuaternionLargePrime