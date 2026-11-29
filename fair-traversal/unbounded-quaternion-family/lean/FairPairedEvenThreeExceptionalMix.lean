import FairPairedEvenThreeExceptionalArithmetic

namespace GillibertFairTraversal.PairedPrimeRouting.EvenThreeExceptional
open QuaternionPrimitive
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

def lowWeight (n : Nat) (b : Bool) :=
  if b then 132*n*n+238*n+105 else 36*n*n+66*n+29
def positiveWeight (n : Nat) (b : Bool) := (if b then 10*(n+1) else 2*(n+1))*(12*n+11)
def negativeWeight (n : Nat) := (4*(n+1)+1)*(12*n+11)

theorem exceptional_balance (n : Nat) (b : Bool) :
    let m := n+1
    let g := lowWeight n b
    let x := positiveWeight n b
    let y := negativeWeight n
    0<g ∧ 0<x ∧ 0<y ∧
    g*(18*m)+g*(18*m-1)+x*(14*m+1)+y*((if b then 10 else 14)*m)=
      g*(12*m)+g*(12*m)+x*(24*m-2)+y*(18*m-1) ∧
    g*(18*m)+g*(18*m-1)+x*(14*m+1)+y*((if b then 10 else 14)*m)=
      g*(18*m-1)+g*(18*m)+x*(10*m)+y*((if b then 20 else 16)*m) := by
  have a : 18*(n+1)-1=18*n+17 := by omega
  have c : 24*(n+1)-2=24*n+22 := by omega
  dsimp only
  rw [a,c]
  cases b <;> simp only [lowWeight,positiveWeight,negativeWeight,Bool.false_eq_true,if_false,if_true]
  all_goals
    refine ⟨by omega,Nat.mul_pos (by omega) (by omega),Nat.mul_pos (by omega) (by omega),?_,?_⟩ <;> grind

theorem exceptional_family_from_four_seeds (n j : Nat) (b : Bool)
    (low mirror pos neg : List (Fin 3))
    (hlo : SeedProfile (n+1) j (by omega) low (18*(n+1)) (12*(n+1)) (18*(n+1)-1))
    (hmi : SeedProfile (n+1) j (by omega) mirror (18*(n+1)-1) (12*(n+1)) (18*(n+1)))
    (hpo : SeedProfile (n+1) j (by omega) pos (14*(n+1)+1) (24*(n+1)-2) (10*(n+1)))
    (hne : SeedProfile (n+1) j (by omega) neg ((if b then 10 else 14)*(n+1))
      (18*(n+1)-1) ((if b then 20 else 16)*(n+1))) : UniformFamily (n+1) j (by omega) := by
  let g := lowWeight n b
  let x := positiveWeight n b
  let y := negativeWeight n
  let K := g*(18*(n+1))+g*(18*(n+1)-1)+x*(14*(n+1)+1)+y*((if b then 10 else 14)*(n+1))
  let fam := [(g,low),(g,mirror),(x,pos),(y,neg)]
  obtain ⟨hg,hx,hy,eq1,eq2⟩ := exceptional_balance n b
  have balance (a : Fin 3) : (fam.map (fun t => t.1*t.2.count a)).sum=K := by
    have cases3 : a=0 ∨ a=1 ∨ a=2 := by
      rcases (show a.val=0 ∨ a.val=1 ∨ a.val=2 by omega) with h|h|h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    rcases cases3 with rfl|rfl|rfl
    all_goals simp only [fam,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
      hlo.2.1,hlo.2.2.1,hlo.2.2.2,hmi.2.1,hmi.2.2.1,hmi.2.2.2,
      hpo.2.1,hpo.2.2.1,hpo.2.2.2,hne.2.1,hne.2.2.1,hne.2.2.2,←Nat.add_assoc]
    · rfl
    · exact eq1.symm
    · exact eq2.symm
  have full := quaternion_family_incidence (n+1) j (by omega) fam K balance (by
    intro t ht
    simp only [fam,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · exact hlo.1
    · exact hmi.1
    · exact hpo.1
    · exact hne.1)
  have positive : 0<g*(18*(n+1)) := Nat.mul_pos hg (by omega)
  refine ⟨fam,2*K,by dsimp only [K]; omega,by simp [fam],?_,full.1,full.2⟩
  intro t ht
  simp only [fam,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact hg
  · exact hg
  · exact hx
  · exact hy

#print axioms exceptional_balance
#print axioms exceptional_family_from_four_seeds

theorem exceptional_family_from_four_seeds_of_size (m j : Nat) (hm : 0<m) (b : Bool)
    (low mirror pos neg : List (Fin 3))
    (hlo : SeedProfile m j hm low (18*m) (12*m) (18*m-1))
    (hmi : SeedProfile m j hm mirror (18*m-1) (12*m) (18*m))
    (hpo : SeedProfile m j hm pos (14*m+1) (24*m-2) (10*m))
    (hne : SeedProfile m j hm neg ((if b then 10 else 14)*m)
      (18*m-1) ((if b then 20 else 16)*m)) : UniformFamily m j hm := by
  obtain ⟨n,rfl⟩ : ∃ n,m=n+1 := ⟨m-1,by omega⟩
  exact exceptional_family_from_four_seeds n j b low mirror pos neg hlo hmi hpo hne

#print axioms exceptional_family_from_four_seeds_of_size
end GillibertFairTraversal.PairedPrimeRouting.EvenThreeExceptional
