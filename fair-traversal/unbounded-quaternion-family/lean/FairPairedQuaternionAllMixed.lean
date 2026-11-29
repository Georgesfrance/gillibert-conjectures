import FairPairedQuaternionMixedPrimeFamilies

namespace GillibertFairTraversal.QuaternionLargePrime
open PairedPrimeRouting PairedPhysicalLift CyclicLift QuaternionPrimitive QuaternionEvenIntegration
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

private def pick (b k : Bool) : Fin 9 :=
  if b then (if k then 4 else 8) else (if k then 3 else 1)
private def exceptional (p : Nat) := p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19

private theorem choice (p j : Nat) (small : exceptional p) (hj : j%2=1) :
    ∃ b : Bool,∀ k : Bool, linear (pick b k) j%4=2 ∧ ¬(p:Int) ∣ linear (pick b k) j := by
  have par (b k : Bool) : linear (pick b k) j%4=2 := by
    cases b <;> cases k
    · change (6+20*(j:Int))%4=2; omega
    · change (6+(-4)*(j:Int))%4=2; omega
    · change (6+16*(j:Int))%4=2; omega
    · change (8+10*(j:Int))%4=2; omega
  by_cases bad : ∃ k,(p:Int) ∣ linear (pick true k) j
  · obtain ⟨k,⟨x,hx⟩⟩ := bad
    refine ⟨false,fun l => ⟨par _ _,?_⟩⟩
    rintro ⟨y,hy⟩
    let a := pick true k
    let b := pick false l
    have d : (p:Int) ∣ A a*B b-A b*B a := by
      change A a+B a*(j:Int)=(p:Int)*x at hx
      change A b+B b*(j:Int)=(p:Int)*y at hy
      exact ⟨x*B b-y*B a,by grind only⟩
    have cert : ∀ (p : Fin 20) (k l : Bool), exceptional p.val →
        ¬p.val ∣ (A (pick true k)*B (pick false l)-A (pick false l)*B (pick true k)).natAbs := by
      unfold exceptional; decide
    have bound : p<20 := by unfold exceptional at small; omega
    exact cert ⟨p,bound⟩ k l small (Int.natAbs_dvd_natAbs.mpr d)
  · exact ⟨true,fun k => ⟨par _ _,fun h => bad ⟨k,h⟩⟩⟩

private def x (b : Bool) := if b then 1 else 5
private def y (b : Bool) := if b then 2 else 7
private def lowerWeight (m : Nat) (b : Bool) := if b then 18*m-3 else 36*m-12
private def upperWeight (m d : Nat) := 12*m+2-3*d
private def total (m d : Nat) (b : Bool) (c : Fin 3) :=
  let low := lowerWeight m b
  let up := upperWeight m d
  let cut := if c=1 then 1 else 0
  x b*up*(colourCount (pick b true) c*m-cut)+y b*up*(colourCount (pick b false) c*m-cut)+
    low*(if c=0 then 18*m else if c=1 then 12*m+d-1 else 18*m-d)+
    low*(if c=0 then 18*m-d else if c=1 then 12*m+d-1 else 18*m)

private theorem equal_counts (m d : Nat) (hm : 0<m) (hd : d≤2*m) (b : Bool) :
    total m d b 1=total m d b 0 ∧ total m d b 2=total m d b 0 := by
  cases b
  · change 5*(12*m+2-3*d)*(18*m-1)+7*(12*m+2-3*d)*(18*m-1)+(36*m-12)*(12*m+d-1)+(36*m-12)*(12*m+d-1)=5*(12*m+2-3*d)*(22*m)+7*(12*m+2-3*d)*(10*m)+(36*m-12)*(18*m)+(36*m-12)*(18*m-d) ∧ 5*(12*m+2-3*d)*(8*m)+7*(12*m+2-3*d)*(20*m)+(36*m-12)*(18*m-d)+(36*m-12)*(18*m)=5*(12*m+2-3*d)*(22*m)+7*(12*m+2-3*d)*(10*m)+(36*m-12)*(18*m)+(36*m-12)*(18*m-d)
    constructor <;> apply Int.ofNat_inj.mp <;>
      simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one,
        Int.natCast_sub (show 3*d≤12*m+2 by omega),Int.natCast_sub (show d≤18*m by omega),
        Int.natCast_sub (show 1≤12*m+d by omega),Int.natCast_sub (show 12≤36*m by omega),
        Int.natCast_sub (show 1≤18*m by omega)] <;> grind only
  · change 1*(12*m+2-3*d)*(24*m-1)+2*(12*m+2-3*d)*(18*m-1)+(18*m-3)*(12*m+d-1)+(18*m-3)*(12*m+d-1)=1*(12*m+2-3*d)*(14*m)+2*(12*m+2-3*d)*(14*m)+(18*m-3)*(18*m)+(18*m-3)*(18*m-d) ∧ 1*(12*m+2-3*d)*(10*m)+2*(12*m+2-3*d)*(16*m)+(18*m-3)*(18*m-d)+(18*m-3)*(18*m)=1*(12*m+2-3*d)*(14*m)+2*(12*m+2-3*d)*(14*m)+(18*m-3)*(18*m)+(18*m-3)*(18*m-d)
    constructor <;> apply Int.ofNat_inj.mp <;>
      simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one,
        Int.natCast_sub (show 3*d≤12*m+2 by omega),Int.natCast_sub (show d≤18*m by omega),
        Int.natCast_sub (show 1≤12*m+d by omega),Int.natCast_sub (show 3≤18*m by omega),
        Int.natCast_sub (show 1≤18*m by omega),Int.natCast_sub (show 1≤24*m by omega)] <;> grind only

private theorem remaining_odd (p r s j : Nat) (prime : QuaternionPrimePowers.Prime p)
    (small : exceptional p) (hj : j%2=1) :
    UniformFamily (size p r s) j (size_pos _ _ _ (by have := prime.1; omega)) := by
  let m := size p r s
  have hm : 0<m := size_pos p r s (by have := prime.1; omega)
  have em : m=4*(p*(2^r*p^s)) := (size_eq p r s).trans (Nat.mul_assoc _ _ _)
  obtain ⟨b,ok⟩ := choice p j small hj
  let w := fun k => openWord m (word (pick b k))
  have h (k : Bool) : SeedProfile m j hm (w k) (colourCount (pick b k) 0*m)
      (colourCount (pick b k) 1*m-1) (colourCount (pick b k) 2*m) := seed p r s j prime hj (pick b k) (ok k).1 (ok k).2
  let d := Nat.gcd (2*m) (2+3*j)
  have hd : d≤2*m := Nat.gcd_le_left _ (by omega)
  have u := h true
  have v := h false
  have l := quaternion_low_seed m j hm (by omega) false
  have t := quaternion_low_seed m j hm (by omega) true
  let fam := [(x b*upperWeight m d,w true),(y b*upperWeight m d,w false),
    (lowerWeight m b,typedB m j false),(lowerWeight m b,typedB m j true)]
  have eq := equal_counts m d hm hd b
  have bal (c : Fin 3) : (fam.map (fun z => z.1*z.2.count c)).sum=total m d b 0 := by
    have cs := (by decide : ∀ k : Fin 3,k=0 ∨ k=1 ∨ k=2) c
    rcases cs with rfl|rfl|rfl
    all_goals simp only [fam,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
      u.2.1,u.2.2.1,u.2.2.2,v.2.1,v.2.2.1,v.2.2.2,
      l.2.1,l.2.2.1,l.2.2.2,t.2.1,t.2.2.1,t.2.2.2,←Nat.add_assoc]
    · rfl
    · exact eq.1
    · exact eq.2
  have full := quaternion_family_incidence m j hm fam _ bal (by
    intro z hz
    simp only [fam,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact u.1
    · exact v.1
    · exact l.1
    · exact t.1)
  have posL : 0<lowerWeight m b := by cases b <;> dsimp [lowerWeight] <;> omega
  have posU : 0<upperWeight m d := by dsimp [upperWeight]; omega
  have px : 0<x b*upperWeight m d := Nat.mul_pos (by cases b <;> decide) posU
  have py : 0<y b*upperWeight m d := Nat.mul_pos (by cases b <;> decide) posU
  have pk : 0<lowerWeight m b*(18*m) := Nat.mul_pos posL (by omega)
  refine ⟨fam,2*total m d b 0,by change 0<2*(_+lowerWeight m b*(18*m)+_); omega,by simp [fam],?_,full.1,full.2⟩
  intro z hz
  simp only [fam,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact px
  · exact py
  · exact posL
  · exact posL

/-- Every parameter for 48 times a fibre size with one odd prime factor and
at least two factors of two, with arbitrary positive odd-prime exponent. -/
theorem every_mixed_prime_parameter (p r s j : Nat)
    (prime : QuaternionPrimePowers.Prime p) (odd : p%2=1) :
    UniformFamily (2^(r+2)*p^(s+1)) j (size_pos _ _ _ (by have := prime.1; omega)) := by
  by_cases large : 19<p
  · exact all_parameters p r s j prime large
  by_cases p3 : p=3
  · subst p; exact all_parameters_at_three _ _ _
  by_cases p5 : p=5
  · subst p; exact all_parameters_at_five _ _ _
  have small : exceptional p := by
    have hp := prime.1
    apply Classical.byContradiction
    intro hn
    unfold exceptional at hn
    have comp : p=9 ∨ p=15 := by omega
    rcases comp with rfl|rfl
    · have := prime.2 3 (by decide); omega
    · have := prime.2 3 (by decide); omega
  by_cases even : j%2=0
  · exact all_even_parameters p r s j prime (by unfold exceptional at small; omega) even
  · exact remaining_odd p r s j prime small (by omega)

#print axioms every_mixed_prime_parameter
end GillibertFairTraversal.QuaternionLargePrime