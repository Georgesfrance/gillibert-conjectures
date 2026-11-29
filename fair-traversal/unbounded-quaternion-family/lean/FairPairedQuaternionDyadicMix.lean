import FairPairedQuaternionFamilyCore

namespace GillibertFairTraversal.QuaternionPrimitive
open PairedPrimeRouting MatchingWord

theorem three_odd_seed_weights (m : Nat) (hm : 0<m) :
    let a := 6*m+1
    let b := 24*m-8
    let K := a*(22*m)+(7*a)*(14*m)+b*(18*m)
    0<b ∧ 0<K ∧
      a*(18*m-1)+(7*a)*(18*m-1)+b*(12*m-1)=K ∧
      a*(8*m)+(7*a)*(16*m)+b*(18*m)=K := by
  dsimp only
  have hp : 0<(6*m+1)*(22*m) := Nat.mul_pos (by omega) (by omega)
  refine ⟨by omega,by omega,?_,?_⟩
  all_goals
    apply Int.ofNat_inj.mp
    simp only [Int.natCast_add,Int.natCast_mul,
      Int.natCast_sub (show 8≤24*m by omega),
      Int.natCast_sub (show 1≤18*m by omega),
      Int.natCast_sub (show 1≤12*m by omega),
      Int.natCast_one]
    grind

/-- A positive natural mixture of three actual physical quaternion seeds.
The words, their Hamiltonicity and their exact profiles are supplied by the
seed constructors; the conclusion is uniform incidence on all actual edges. -/
theorem uniform_of_three_odd_seeds (m j : Nat) (hm : 0<m)
    (u v w : List (Fin 3))
    (hu : SeedProfile m j hm u (22*m) (18*m-1) (8*m))
    (hv : SeedProfile m j hm v (14*m) (18*m-1) (16*m))
    (hw : SeedProfile m j hm w (18*m) (12*m-1) (18*m)) :
    UniformFamily m j hm := by
  let a := 6*m+1
  let b := 24*m-8
  let K := a*(22*m)+(7*a)*(14*m)+b*(18*m)
  let family : List (Nat × List (Fin 3)) := [(a,u),(7*a,v),(b,w)]
  have mix := three_odd_seed_weights m hm
  change 0<b ∧ 0<K ∧ _=K ∧ _=K at mix
  have balanced (c : Fin 3) : (family.map (fun z => z.1*z.2.count c)).sum=K := by
    have cases : c=0 ∨ c=1 ∨ c=2 := by
      rcases (show c.val=0 ∨ c.val=1 ∨ c.val=2 by omega) with h|h|h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    rcases cases with rfl|rfl|rfl
    all_goals simp only [family,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
      hu.2.1,hu.2.2.1,hu.2.2.2,hv.2.1,hv.2.2.1,hv.2.2.2,
      hw.2.1,hw.2.2.1,hw.2.2.2,←Nat.add_assoc]
    · rfl
    · exact mix.2.2.1
    · exact mix.2.2.2
  have full := quaternion_family_incidence m j hm family K balanced (by
    intro z hz
    simp only [family,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    · exact hu.1
    · exact hv.1
    · exact hw.1)
  refine ⟨family,2*K,by have := mix.2.1; omega,by simp [family],?_,full.1,full.2⟩
  intro z hz
  simp only [family,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact (show 0<a by dsimp only [a]; omega)
  · exact Nat.mul_pos (by decide) (show 0<a by dsimp only [a]; omega)
  · exact mix.1

#print axioms three_odd_seed_weights
#print axioms uniform_of_three_odd_seeds
end GillibertFairTraversal.QuaternionPrimitive
