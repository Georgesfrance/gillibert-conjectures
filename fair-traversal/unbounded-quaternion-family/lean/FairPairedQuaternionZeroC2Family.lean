import FairPairedQuaternionZeroC2
import FairPairedQuaternionEvenMUniformFamily

namespace GillibertFairTraversal.QuaternionZeroC2
open PairedPrimeRouting PairedPhysicalLift CyclicLift QuaternionPrimitive QuaternionEvenIntegration

theorem C2_mix (L : Nat) (hL : 0<L) :
    let a := 24*L-4
    let b := 48*L-5
    let K := a*(44*L-1)+(7*a)*(28*L)+b*(36*L)+b*(36*L-2)
    0<a ∧ 0<b ∧ 0<K ∧
      a*(36*L+1)+(7*a)*(36*L-1)+b*(24*L+1)+b*(24*L+1)=K ∧
      a*(16*L-1)+(7*a)*(32*L)+b*(36*L-2)+b*(36*L)=K := by
  dsimp only
  have hp : 0<(24*L-4)*(44*L-1) := Nat.mul_pos (by omega) (by omega)
  refine ⟨by omega,by omega,by omega,?_,?_⟩
  all_goals
    apply Int.ofNat_inj.mp
    simp only [Int.natCast_add,Int.natCast_mul,
      Int.natCast_sub (show 4≤24*L by omega),Int.natCast_sub (show 5≤48*L by omega),
      Int.natCast_sub (show 1≤44*L by omega),Int.natCast_sub (show 2≤36*L by omega),
      Int.natCast_sub (show 1≤36*L by omega),Int.natCast_sub (show 1≤16*L by omega),
      Int.natCast_add,Int.natCast_mul,Int.natCast_one]
    grind

theorem two_mod_four_zero_quaternion_uniform_family (L : Nat) (hL : 0<L)
    (odd : L%2=1) (hc3 : Nat.Coprime L 3) : QuaternionPrimitive.UniformFamily (2*L) 0 (by omega) := by
  have Cseed := quaternion_C2_seed L hL odd hc3
  have hcE : Nat.Coprime (2*L) 3 := Nat.coprime_mul_iff_left.mpr ⟨by decide,hc3⟩
  have Eseed := QuaternionSplitBase.quaternion_E_seed (2*L) 0 (by omega) (by omega) hcE
  have hB := QuaternionEvenIntegration.quaternion_low_seed (2*L) 0 (by omega) (by omega) false
  have hM := QuaternionEvenIntegration.quaternion_low_seed (2*L) 0 (by omega) (by omega) true
  have hd : Nat.gcd (2*(2*L)) (2+3*0)=2 := by
    change Nat.gcd (2*(2*L)) 2=2
    exact Nat.gcd_eq_right (by exact ⟨2*L,rfl⟩)
  rw [show 14*(2*L)=28*L by omega,show 18*(2*L)=36*L by omega,show 16*(2*L)=32*L by omega] at Eseed
  dsimp only at hB hM
  rw [hd] at hB hM
  have Bseed : QuaternionPrimitive.SeedProfile (2*L) 0 (by omega) (typedB (2*L) 0 false)
      (36*L) (24*L+1) (36*L-2) := by
    simpa only [if_false,Bool.false_eq_true,show 18*(2*L)=36*L by omega,
      show 12*(2*L)+2-1=24*L+1 by omega] using hB
  have Mseed : QuaternionPrimitive.SeedProfile (2*L) 0 (by omega) (typedB (2*L) 0 true)
      (36*L-2) (24*L+1) (36*L) := by
    simpa only [if_true,show 18*(2*L)=36*L by omega,show 12*(2*L)+2-1=24*L+1 by omega] using hM
  let a := 24*L-4
  let b := 48*L-5
  let K := a*(44*L-1)+(7*a)*(28*L)+b*(36*L)+b*(36*L-2)
  let family : List (Nat × List (Fin 3)) :=
    [(a,word L),(7*a,openWord (2*L) E),(b,typedB (2*L) 0 false),(b,typedB (2*L) 0 true)]
  have mix := C2_mix L hL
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
  have full := quaternion_family_incidence (2*L) 0 (by omega) family K balanced (by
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
  · exact Nat.mul_pos (by decide) mix.1
  · exact mix.2.1
  · exact mix.2.1

theorem even_m_zero_quaternion_uniform_family_of_coprime_three (m : Nat) (hm : 0<m)
    (heven : m%2=0) (hc3 : Nat.Coprime m 3) : QuaternionPrimitive.UniformFamily m 0 hm := by
  rcases (show m%4=0 ∨ m%4=2 by omega) with hfour|htwo
  · exact four_divides_m_zero_quaternion_uniform_family m hm hfour hc3
  · have he : m=2*(m/2) := by omega
    have hc : Nat.Coprime (2*(m/2)) 3 := by simpa only [←he] using hc3
    have res := two_mod_four_zero_quaternion_uniform_family (m/2) (by omega) (by omega)
      (Nat.coprime_mul_iff_left.mp hc).2
    simpa only [←he] using res

#print axioms two_mod_four_zero_quaternion_uniform_family
#print axioms even_m_zero_quaternion_uniform_family_of_coprime_three
end GillibertFairTraversal.QuaternionZeroC2
