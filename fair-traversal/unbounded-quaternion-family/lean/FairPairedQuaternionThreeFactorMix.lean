import FairPairedQuaternionOddPairSeeds
import FairPairedQuaternionThreeFactorCharts

namespace GillibertFairTraversal.QuaternionThreeFactorCharts
open PairedPrimeRouting PairedPhysicalLift CyclicLift QuaternionPrimitive

def weight (m : Nat) (g : Fin 10) (i : Fin 3) := ([15*m+7,48*m-16,9*m+9,15*m-20,15*m+16,6*m+4,24*m-8,9*m+3,3*m+5,12*m-7,6*m+4,0*m+3,12*m-19,12*m+8,12*m+11,15*m-20,9*m+6,30*m+14,12*m-19,18*m+9,15*m+10,15*m+10,12*m-7,18*m-3,30*m-7,15*m+4,0*m+3,24*m+1,48*m-16,0*m+15] : List Nat)[3*g.val+i.val]!
def nedge (m : Nat) (g : Fin 10) (i c : Fin 3) := counts (idx g i) c*m-(if c=1 then 1 else 0)
def total (m : Nat) (g : Fin 10) (c : Fin 3) := weight m g 0*nedge m g 0 c +
  weight m g 1*nedge m g 1 c + weight m g 2*nedge m g 2 c

private theorem weights (m : Nat) (hm : 3≤m) (g : Fin 10) :
    0<weight m g 0 ∧ 0<weight m g 1 ∧ 0<weight m g 2 ∧
    0<nedge m g 0 0 ∧ total m g 1=total m g 0 ∧ total m g 2=total m g 0 := by
  rcases (by decide : ∀ k : Fin 10,k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9) g with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change 0<15*m+7 ∧ 0<48*m-16 ∧ 0<9*m+9 ∧ 0<11*m ∧ (15*m+7)*(18*m-1)+(48*m-16)*(15*m-1)+(9*m+9)*(18*m-1)=(15*m+7)*(11*m)+(48*m-16)*(17*m)+(9*m+9)*(19*m) ∧ (15*m+7)*(19*m)+(48*m-16)*(16*m)+(9*m+9)*(11*m)=(15*m+7)*(11*m)+(48*m-16)*(17*m)+(9*m+9)*(19*m)
    have : 18*m-1+1=18*m := by omega
    have : 15*m-1+1=15*m := by omega
    have : 48*m-16+16=48*m := by omega
    exact ⟨by omega,by omega,by omega,by omega,by grind only,by grind only⟩
  · change 0<15*m-20 ∧ 0<15*m+16 ∧ 0<6*m+4 ∧ 0<17*m ∧ (15*m-20)*(15*m-1)+(15*m+16)*(15*m-1)+(6*m+4)*(21*m-1)=(15*m-20)*(17*m)+(15*m+16)*(19*m)+(6*m+4)*(6*m) ∧ (15*m-20)*(16*m)+(15*m+16)*(14*m)+(6*m+4)*(21*m)=(15*m-20)*(17*m)+(15*m+16)*(19*m)+(6*m+4)*(6*m)
    have : 15*m-1+1=15*m := by omega
    have : 21*m-1+1=21*m := by omega
    have : 15*m-20+20=15*m := by omega
    exact ⟨by omega,by omega,by omega,by omega,by grind only,by grind only⟩
  · change 0<24*m-8 ∧ 0<9*m+3 ∧ 0<3*m+5 ∧ 0<17*m ∧ (24*m-8)*(15*m-1)+(9*m+3)*(18*m-1)+(3*m+5)*(18*m-1)=(24*m-8)*(17*m)+(9*m+3)*(13*m)+(3*m+5)*(17*m) ∧ (24*m-8)*(16*m)+(9*m+3)*(17*m)+(3*m+5)*(13*m)=(24*m-8)*(17*m)+(9*m+3)*(13*m)+(3*m+5)*(17*m)
    have : 15*m-1+1=15*m := by omega
    have : 18*m-1+1=18*m := by omega
    have : 24*m-8+8=24*m := by omega
    exact ⟨by omega,by omega,by omega,by omega,by grind only,by grind only⟩
  · change 0<12*m-7 ∧ 0<6*m+4 ∧ 0<0*m+3 ∧ 0<17*m ∧ (12*m-7)*(15*m-1)+(6*m+4)*(18*m-1)+(0*m+3)*(15*m-1)=(12*m-7)*(17*m)+(6*m+4)*(14*m)+(0*m+3)*(19*m) ∧ (12*m-7)*(16*m)+(6*m+4)*(16*m)+(0*m+3)*(14*m)=(12*m-7)*(17*m)+(6*m+4)*(14*m)+(0*m+3)*(19*m)
    have : 15*m-1+1=15*m := by omega
    have : 18*m-1+1=18*m := by omega
    have : 12*m-7+7=12*m := by omega
    exact ⟨by omega,by omega,by omega,by omega,by grind only,by grind only⟩
  · change 0<12*m-19 ∧ 0<12*m+8 ∧ 0<12*m+11 ∧ 0<17*m ∧ (12*m-19)*(15*m-1)+(12*m+8)*(18*m-1)+(12*m+11)*(15*m-1)=(12*m-19)*(17*m)+(12*m+8)*(10*m)+(12*m+11)*(21*m) ∧ (12*m-19)*(16*m)+(12*m+8)*(20*m)+(12*m+11)*(12*m)=(12*m-19)*(17*m)+(12*m+8)*(10*m)+(12*m+11)*(21*m)
    have : 15*m-1+1=15*m := by omega
    have : 18*m-1+1=18*m := by omega
    have : 12*m-19+19=12*m := by omega
    exact ⟨by omega,by omega,by omega,by omega,by grind only,by grind only⟩
  · change 0<15*m-20 ∧ 0<9*m+6 ∧ 0<30*m+14 ∧ 0<17*m ∧ (15*m-20)*(15*m-1)+(9*m+6)*(21*m-1)+(30*m+14)*(15*m-1)=(15*m-20)*(17*m)+(9*m+6)*(21*m)+(30*m+14)*(14*m) ∧ (15*m-20)*(16*m)+(9*m+6)*(6*m)+(30*m+14)*(19*m)=(15*m-20)*(17*m)+(9*m+6)*(21*m)+(30*m+14)*(14*m)
    have : 15*m-1+1=15*m := by omega
    have : 21*m-1+1=21*m := by omega
    have : 15*m-20+20=15*m := by omega
    exact ⟨by omega,by omega,by omega,by omega,by grind only,by grind only⟩
  · change 0<12*m-19 ∧ 0<18*m+9 ∧ 0<15*m+10 ∧ 0<17*m ∧ (12*m-19)*(15*m-1)+(18*m+9)*(15*m-1)+(15*m+10)*(18*m-1)=(12*m-19)*(17*m)+(18*m+9)*(12*m)+(15*m+10)*(20*m) ∧ (12*m-19)*(16*m)+(18*m+9)*(21*m)+(15*m+10)*(10*m)=(12*m-19)*(17*m)+(18*m+9)*(12*m)+(15*m+10)*(20*m)
    have : 15*m-1+1=15*m := by omega
    have : 18*m-1+1=18*m := by omega
    have : 12*m-19+19=12*m := by omega
    exact ⟨by omega,by omega,by omega,by omega,by grind only,by grind only⟩
  · change 0<15*m+10 ∧ 0<12*m-7 ∧ 0<18*m-3 ∧ 0<16*m ∧ (15*m+10)*(18*m-1)+(12*m-7)*(15*m-1)+(18*m-3)*(15*m-1)=(15*m+10)*(16*m)+(12*m-7)*(19*m)+(18*m-3)*(14*m) ∧ (15*m+10)*(14*m)+(12*m-7)*(14*m)+(18*m-3)*(19*m)=(15*m+10)*(16*m)+(12*m-7)*(19*m)+(18*m-3)*(14*m)
    have : 18*m-1+1=18*m := by omega
    have : 15*m-1+1=15*m := by omega
    have : 12*m-7+7=12*m := by omega
    have : 18*m-3+3=18*m := by omega
    exact ⟨by omega,by omega,by omega,by omega,by grind only,by grind only⟩
  · change 0<30*m-7 ∧ 0<15*m+4 ∧ 0<0*m+3 ∧ 0<17*m ∧ (30*m-7)*(15*m-1)+(15*m+4)*(18*m-1)+(0*m+3)*(21*m-1)=(30*m-7)*(17*m)+(15*m+4)*(14*m)+(0*m+3)*(16*m) ∧ (30*m-7)*(16*m)+(15*m+4)*(16*m)+(0*m+3)*(11*m)=(30*m-7)*(17*m)+(15*m+4)*(14*m)+(0*m+3)*(16*m)
    have : 15*m-1+1=15*m := by omega
    have : 18*m-1+1=18*m := by omega
    have : 21*m-1+1=21*m := by omega
    have : 30*m-7+7=30*m := by omega
    exact ⟨by omega,by omega,by omega,by omega,by grind only,by grind only⟩
  · change 0<24*m+1 ∧ 0<48*m-16 ∧ 0<0*m+15 ∧ 0<10*m ∧ (24*m+1)*(18*m-1)+(48*m-16)*(15*m-1)+(0*m+15)*(18*m-1)=(24*m+1)*(10*m)+(48*m-16)*(19*m)+(0*m+15)*(18*m) ∧ (24*m+1)*(20*m)+(48*m-16)*(14*m)+(0*m+15)*(12*m)=(24*m+1)*(10*m)+(48*m-16)*(19*m)+(0*m+15)*(18*m)
    have : 18*m-1+1=18*m := by omega
    have : 15*m-1+1=15*m := by omega
    have : 48*m-16+16=48*m := by omega
    exact ⟨by omega,by omega,by omega,by omega,by grind only,by grind only⟩

theorem uniform_from_row (m j : Nat) (hm : 3≤m) (odd : m%2=1) (g : Fin 10)
    (hj : ∀ i,phase (idx g i)=j%2)
    (cp : ∀ i,Nat.Coprime m (A (idx g i)+B (idx g i)*(j:Int)).natAbs) :
    UniformFamily m j (by omega) := by
  let w := fun i => openWord m (word (idx g i))
  have seed (i : Fin 3) :
      SeedProfile m j (by omega) (w i) (nedge m g i 0) (nedge m g i 1) (nedge m g i 2) := by
    let t := idx g i
    obtain ⟨letters,prof,last,valid,trace⟩ := dataFacts t
    have ch : ChartFor (j%2) (word t) := (hj i) ▸ chart t
    have par : (A t+B t*(j:Int)+(m:Int)*twist t)%2=0 := by
      have cert : ∀ t : Fin 22,(A t+B t*(phase t:Int)+twist t)%2=0 := by decide
      have e : (j:Int)=(phase t:Int)+2*((j/2:Nat):Int) := by
        have a := Nat.mod_add_div j 2
        rw [←hj i] at a
        exact_mod_cast a.symm
      have mo : (m:Int)=1+2*((m/2:Nat):Int) := by
        have a := Nat.mod_add_div m 2
        rw [odd] at a
        exact_mod_cast a.symm
      have eq : A t+B t*(j:Int)+(m:Int)*twist t=(A t+B t*(phase t:Int)+twist t)+2*(B t*(j/2:Nat)+(m/2:Nat)*twist t) := by rw [e,mo]; grind only
      rw [eq,Int.add_mul_emod_self_left]; exact cert t
    simpa only [nedge,show (0:Fin 3)≠1 by decide,show (2:Fin 3)≠1 by decide,if_false,if_true,Nat.sub_zero]
      using QuaternionOddPairTours.seed_coprime m j odd _ _ _ _ _ _ _ ch letters prof last valid trace par (cp i)
  let fam := [(weight m g 0,w 0),(weight m g 1,w 1),(weight m g 2,w 2)]
  obtain ⟨p0,p1,p2,h0,h1,h2⟩ := weights m hm g
  have bal (c : Fin 3) : (fam.map (fun t => t.1*t.2.count c)).sum=total m g 0 := by
    rcases (by decide : ∀ k : Fin 3,k=0 ∨ k=1 ∨ k=2) c with rfl|rfl|rfl
    all_goals simp only [fam,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,←Nat.add_assoc,
      (seed 0).2.1,(seed 0).2.2.1,(seed 0).2.2.2,(seed 1).2.1,(seed 1).2.2.1,(seed 1).2.2.2,
      (seed 2).2.1,(seed 2).2.2.1,(seed 2).2.2.2]
    · rfl
    · exact h1
    · exact h2
  have full := quaternion_family_incidence m j (by omega) fam _ bal (by
    intro t h
    simp only [fam,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact (seed 0).1
    · exact (seed 1).1
    · exact (seed 2).1)
  have pos := Nat.mul_pos p0 h0
  refine ⟨fam,2*total m g 0,by unfold total; omega,by simp [fam],?_,full.1,full.2⟩
  intro t h
  simp only [fam,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact p0
  · exact p1
  · exact p2

#print axioms uniform_from_row
end GillibertFairTraversal.QuaternionThreeFactorCharts