import FairPairedPrimitiveSeeds
import FairPairedBExactPath

namespace GillibertFairTraversal.PairedPrimitive
open PairedPrimeRouting PairedBBackwardPath MatchingWord

def typedB (m j : Nat) (mirror : Bool) := (BPathWord m j mirror).map (Fin.ofNat 3)

theorem low_seed (m j : Nat) (hm : 0<m) (mirror : Bool) :
    let d := Nat.gcd (2*m) (2+3*j)
    SeedProfile m j hm (typedB m j mirror) (if mirror then 18*m-d else 18*m)
      (12*m+d-1) (if mirror then 18*m else 18*m-d) := by
  obtain ⟨p,hi,hs,step,hp,hl⟩ := arbitrary_split_B_exact_path m j hm mirror
  let raw := BPathWord m j mirror
  let w := typedB m j mirror
  have length_eq : w.length=raw.length := List.length_map _
  have len : w.length+1=48*m := by simp only [w,typedB,List.length_map,hl]; omega
  have colour (i : Nat) (h : i<w.length) : ∃ c : Fin 3, raw[i]?=some c.val ∧
      physicalStep (2*m) j (by omega) false (p ⟨i,by omega⟩) c=p ⟨i+1,by omega⟩ :=
    step ⟨i,by omega⟩ (show i+1<48*m by omega)
  have valAt (i : Nat) (h : i<w.length) : (w[i]).val=raw[i]'(by omega) := by
    obtain ⟨c,hc,_⟩ := colour i h
    rw [List.getElem?_eq_getElem (by omega),Option.some.injEq] at hc
    simp only [w,typedB,List.getElem_map]
    change (Fin.ofNat 3 (raw[i]'(by omega))).val=_
    rw [hc]
    exact Nat.mod_eq_of_lt c.isLt
  have vals : w.map Fin.val = raw := by
    apply List.ext_getElem
    · simp [w,typedB,raw]
    · intro i h₁ h₂
      rw [List.getElem_map]
      exact valAt i (by simpa only [List.length_map] using h₁)
  refine ⟨⟨p ⟨0,by omega⟩,indexed_seed_replay (by omega) _ w len p hi hs ?_⟩,?_⟩
  · intro i h
    obtain ⟨c,hc,he⟩ := colour i h
    rw [List.getElem?_eq_getElem (by omega),Option.some.injEq] at hc
    have eqn : w[i]=c := Fin.ext ((valAt i h).trans hc)
    rw [eqn]
    exact he
  · change profile raw = _ at hp
    rw [←vals] at hp
    cases mirror <;>
      simp only [profile,List.cons.injEq,and_true,Bool.false_eq_true,if_false,if_true] at hp ⊢ <;>
      exact ⟨(value_count w 0).symm.trans hp.1,(value_count w 1).symm.trans hp.2.1,
        (value_count w 2).symm.trans hp.2.2⟩

/-- Uniform positive incidence by Hamilton paths, for the indicated
infinite subfamily of the split 001122 model. -/
theorem primitive_split_uniform_family (m j : Nat) (hm : 0<m) (hj : j%2=0)
    (hc : Nat.Coprime m 3) (he : Nat.Coprime m (3+8*j)) : UniformFamily m j hm := by
  apply uniform_family_of_B_pair m j (Nat.gcd (2*m) (2+3*j)) hm
    (Nat.gcd_pos_of_pos_left _ (by omega)) (Nat.gcd_le_left _ (by omega)) hj hc he
    (typedB m j false) (typedB m j true)
  · exact low_seed m j hm false
  · exact low_seed m j hm true

#print axioms primitive_split_uniform_family

theorem split_zero_parameter_uniform_family (m : Nat) (hm : 0<m)
    (hc : Nat.Coprime m 3) : UniformFamily m 0 hm :=
  primitive_split_uniform_family m 0 hm rfl hc hc

#print axioms split_zero_parameter_uniform_family
end GillibertFairTraversal.PairedPrimitive
