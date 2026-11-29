import FairPairedQuaternionBExactPath
import FairPairedQuaternionSplitBaseSeeds

namespace GillibertFairTraversal.QuaternionEvenIntegration
open PairedPrimeRouting PairedPhysicalLift CyclicLift MatchingWord QuaternionPrimitive

def typedB (m j : Nat) (mirror : Bool) := (QuaternionBBackwardPath.BPathWord m j mirror).map (Fin.ofNat 3)

theorem quaternion_low_seed (m j : Nat) (hm : 0<m) (heven : m%2=0) (mirror : Bool) :
    let d := Nat.gcd (2*m) (2+3*j)
    QuaternionPrimitive.SeedProfile m j hm (typedB m j mirror) (if mirror then 18*m-d else 18*m)
      (12*m+d-1) (if mirror then 18*m else 18*m-d) := by
  obtain ⟨p,hi,hs,step,hp,hl⟩ := QuaternionBBackwardPath.arbitrary_quaternion_B_exact_path m j hm heven mirror
  let raw := QuaternionBBackwardPath.BPathWord m j mirror
  let w := typedB m j mirror
  have length_eq : w.length=raw.length := List.length_map _
  have len : w.length+1=48*m := by simp only [w,typedB,List.length_map,hl]; omega
  have colour (i : Nat) (h : i<w.length) : ∃ c : Fin 3, raw[i]?=some c.val ∧
      physicalStep (2*m) j (by omega) true (p ⟨i,by omega⟩) c=p ⟨i+1,by omega⟩ :=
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
      exact ⟨(PairedPrimitive.value_count w 0).symm.trans hp.1,(PairedPrimitive.value_count w 1).symm.trans hp.2.1,
        (PairedPrimitive.value_count w 2).symm.trans hp.2.2⟩

theorem primitive_even_m_quaternion_uniform_family (m j : Nat) (hm : 0<m) (heven : m%2=0)
    (hj : j%2=0) (hC : Nat.Coprime m (3+m/2)) (hE : Nat.Coprime m (3+8*j)) :
    QuaternionPrimitive.UniformFamily m j hm := by
  apply QuaternionSplitBase.quaternion_uniform_family_of_B_pair m j (Nat.gcd (2*m) (2+3*j)) hm heven
    (Nat.gcd_pos_of_pos_left _ (by omega)) (Nat.gcd_le_left _ (by omega)) hj hC hE
    (typedB m j false) (typedB m j true)
  · exact quaternion_low_seed m j hm heven false
  · exact quaternion_low_seed m j hm heven true

theorem zero_C_primitive_of_four_divides (m : Nat) (hm : 0<m) (hfour : m%4=0)
    (hc : Nat.Coprime m 3) : Nat.Coprime m (3+m/2) := by
  have heven : m%2=0 := by omega
  have noeven : ¬2 ∣ 3+m/2 := by
    intro h
    have hh := Nat.mod_eq_zero_of_dvd h
    omega
  have nothree : ¬3 ∣ m := by
    intro h
    have hh := Nat.dvd_gcd h (Nat.dvd_refl 3)
    rw [show Nat.gcd m 3=1 from hc] at hh
    exact (by decide : ¬3 ∣ 1) hh
  rcases QuaternionSplitBase.zero_C_component_cases m hm heven with h|h|h|h
  · exact h
  · have hh := Nat.gcd_dvd_right m (3+m/2)
    rw [h] at hh
    exact (noeven hh).elim
  · have hh := Nat.gcd_dvd_left m (3+m/2)
    rw [h] at hh
    exact (nothree hh).elim
  · have hh := Nat.gcd_dvd_left m (3+m/2)
    rw [h] at hh
    exact (nothree (Nat.dvd_trans (by decide : 3 ∣ 6) hh)).elim

/-- An unconditional physical UniformFamily for this infinite quaternion
subfamily. All Hamilton paths, charts and lower profiles are constructed. -/
theorem four_divides_m_zero_quaternion_uniform_family (m : Nat) (hm : 0<m)
    (hfour : m%4=0) (hc : Nat.Coprime m 3) : QuaternionPrimitive.UniformFamily m 0 hm := by
  apply primitive_even_m_quaternion_uniform_family m 0 hm (by omega) rfl
    (zero_C_primitive_of_four_divides m hm hfour hc)
  exact hc

#print axioms quaternion_low_seed
#print axioms primitive_even_m_quaternion_uniform_family
#print axioms four_divides_m_zero_quaternion_uniform_family
end GillibertFairTraversal.QuaternionEvenIntegration
