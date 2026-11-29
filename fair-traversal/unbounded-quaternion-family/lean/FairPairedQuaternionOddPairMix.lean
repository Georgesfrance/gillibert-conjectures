import FairPairedQuaternionOddPairSeeds

namespace GillibertFairTraversal.QuaternionOddPairTours
open PairedPrimeRouting PairedPhysicalLift CyclicLift QuaternionPrimitive

def idx (g i : Fin 3) := Fin.ofNat 9 (3*g.val+i.val)
def weight (m : Nat) (g i : Fin 3) := ([15*m+10,12*m-7,18*m-3,15*m+10,15*m-20,60*m+10,21*m+14,12*m-19,30*m+5] : List Nat)[(idx g i).val]!
def nedge (m : Nat) (g i c : Fin 3) := counts (idx g i) c*m-(if c=1 then 1 else 0)
def total (m : Nat) (g c : Fin 3) := weight m g 0*nedge m g 0 c +
  weight m g 1*nedge m g 1 c + weight m g 2*nedge m g 2 c

private theorem weights (m : Nat) (hm : 3≤m) (g : Fin 3) :
    0<weight m g 0 ∧ 0<weight m g 1 ∧ 0<weight m g 2 ∧
    0<nedge m g 0 0 ∧ total m g 1=total m g 0 ∧ total m g 2=total m g 0 := by
  rcases (by decide : ∀ k : Fin 3,k=0 ∨ k=1 ∨ k=2) g with rfl|rfl|rfl
  · change 0<15*m+10 ∧ 0<12*m-7 ∧ 0<18*m-3 ∧ 0<16*m ∧ (15*m+10)*(18*m-1)+(12*m-7)*(15*m-1)+(18*m-3)*(15*m-1)=(15*m+10)*(16*m)+(12*m-7)*(19*m)+(18*m-3)*(14*m) ∧ (15*m+10)*(14*m)+(12*m-7)*(14*m)+(18*m-3)*(19*m)=(15*m+10)*(16*m)+(12*m-7)*(19*m)+(18*m-3)*(14*m)
    have : 18*m-1+1=18*m := by omega
    have : 15*m-1+1=15*m := by omega
    have : 12*m-7+7=12*m := by omega
    have : 18*m-3+3=18*m := by omega
    exact ⟨by omega,by omega,by omega,by omega,by grind only,by grind only⟩
  · change 0<15*m+10 ∧ 0<15*m-20 ∧ 0<60*m+10 ∧ 0<21*m ∧ (15*m+10)*(21*m-1)+(15*m-20)*(15*m-1)+(60*m+10)*(15*m-1)=(15*m+10)*(21*m)+(15*m-20)*(19*m)+(60*m+10)*(14*m) ∧ (15*m+10)*(6*m)+(15*m-20)*(14*m)+(60*m+10)*(19*m)=(15*m+10)*(21*m)+(15*m-20)*(19*m)+(60*m+10)*(14*m)
    have : 21*m-1+1=21*m := by omega
    have : 15*m-1+1=15*m := by omega
    have : 15*m-20+20=15*m := by omega
    exact ⟨by omega,by omega,by omega,by omega,by grind only,by grind only⟩
  · change 0<21*m+14 ∧ 0<12*m-19 ∧ 0<30*m+5 ∧ 0<20*m ∧ (21*m+14)*(18*m-1)+(12*m-19)*(15*m-1)+(30*m+5)*(15*m-1)=(21*m+14)*(20*m)+(12*m-19)*(19*m)+(30*m+5)*(12*m) ∧ (21*m+14)*(10*m)+(12*m-19)*(14*m)+(30*m+5)*(21*m)=(21*m+14)*(20*m)+(12*m-19)*(19*m)+(30*m+5)*(12*m)
    have : 18*m-1+1=18*m := by omega
    have : 15*m-1+1=15*m := by omega
    have : 12*m-19+19=12*m := by omega
    exact ⟨by omega,by omega,by omega,by omega,by grind only,by grind only⟩

theorem uniform_from_row (m j : Nat) (hm : 3≤m) (odd : m%2=1) (g : Fin 3)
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
      have cert : ∀ t : Fin 9,(A t+B t*(phase t:Int)+twist t)%2=0 := by decide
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
      using seed_coprime m j odd _ _ _ _ _ _ _ ch letters prof last valid trace par (cp i)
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
end GillibertFairTraversal.QuaternionOddPairTours