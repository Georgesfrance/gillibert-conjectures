import FairOddGPCRTFairness
import FairOddInvolutoryArithmetic
import FairGeneralizedPetersenSign

namespace GillibertFairTraversal.GeneralizedPetersen

def modulusIso (n m k : ℕ) (h : n=m) : graph n k ≃g graph m k := by
  subst m
  exact 1

theorem fair_odd_prism (n : ℕ) (hn : 3 ≤ n) (ho : Odd n) :
    letI : NeZero n := ⟨by omega⟩
    Fair (graph n 1) := by
  classical
  have : NeZero n := ⟨by omega⟩
  obtain ⟨v,hv⟩ := ho
  let q := v-1
  have hnq : n=2*q+3 := by dsimp [q]; omega
  have hcop : (2*q+3).Coprime 1 := Nat.coprime_one_right _
  have hk : ZMod.chineseRemainder hcop (1 : ZMod ((2*q+3)*1))=(1,-1) := by
    rw [map_one]
    apply Prod.ext
    · rfl
    · exact Subsingleton.elim _ _
  have hF := OddGPCRT.fair_generalized_petersen_of_odd_crt q 1 1
    (by omega) (by exact ⟨0,by omega⟩) hcop hk
  have hmod : (2*q+3)*1=n := by omega
  have : NeZero ((2*q+3)*1) := ⟨by omega⟩
  exact fair_of_graphIso (modulusIso _ _ 1 hmod) hF

/-- Actual Fair family for every odd ring length and every involutory
inner step. The arithmetic split, both paths and all profiles are derived. -/
theorem fair_odd_generalized_petersen_of_square_one
    (n k : ℕ) (hn : 3 ≤ n) (ho : Odd n) (hsq : (k : ZMod n)^2=1) :
    letI : NeZero n := ⟨by omega⟩
    Fair (graph n k) := by
  classical
  have : NeZero n := ⟨by omega⟩
  have hk : 0 < k := by
    by_contra h
    have hk₀ : k=0 := by omega
    have hz : (1 : ZMod n)=0 := by
      simpa only [hk₀,Nat.cast_zero,zero_pow (by decide : 2≠0)] using hsq.symm
    exact CyclicVoltage.cyclic_one_ne_zero n hn hz
  let r := splitLeft n k
  let s := splitRight n k
  have hro : Odd r := split_odd_left n k ho
  have hso : Odd s := split_odd_right n k ho
  have hs₀ : 0 < s := by obtain ⟨v,hv⟩ := hso; omega
  have hcop : r.Coprime s := split_coprime n k ho hk
  have hprod : r*s=n := split_product n k ho hk hsq
  have hcrt : ZMod.chineseRemainder hcop (k : ZMod (r*s))=(1,-1) :=
    split_crt_step n k ho hk
  by_cases hr : 3 ≤ r
  · obtain ⟨v,hv⟩ := hro
    have hrq : r=2*(v-1)+3 := by omega
    have hcop' : (2*(v-1)+3).Coprime s := by simpa only [hrq] using hcop
    have hleft : (k : ZMod r)=1 := by
      have h := hcrt
      rw [map_natCast] at h
      exact congrArg Prod.fst h
    have hright : (k : ZMod s)= -1 := by
      have h := hcrt
      rw [map_natCast] at h
      exact congrArg Prod.snd h
    rw [hrq] at hleft
    have hcrt' : ZMod.chineseRemainder hcop'
        (k : ZMod ((2*(v-1)+3)*s))=(1,-1) := by
      rw [map_natCast]
      apply Prod.ext
      · exact hleft
      · exact hright
    have hF := OddGPCRT.fair_generalized_petersen_of_odd_crt
      (v-1) s k hs₀ hso hcop' hcrt'
    have hn' : (2*(v-1)+3)*s=n := by simpa only [hrq] using hprod
    have : NeZero ((2*(v-1)+3)*s) := ⟨by omega⟩
    exact fair_of_graphIso (modulusIso _ _ k hn') hF
  · have hr₁ : r=1 := by obtain ⟨v,hv⟩ := hro; omega
    have hsn : s=n := by simpa only [hr₁,one_mul] using hprod
    have hdiv : n ∣ k+1 := by
      have h : s ∣ k+1 := Nat.gcd_dvd_right n (k+1)
      simpa only [hsn] using h
    have hz : ((k+1 : ℕ) : ZMod n)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
    have hkneg : (k : ZMod n)= -1 := by
      have h : (k : ZMod n)+1=0 := by simpa only [Nat.cast_add,Nat.cast_one] using hz
      linear_combination h
    have hsign : (1 : ZMod n)= -(k : ZMod n) := by simp only [hkneg,neg_neg]
    apply fair_of_graphIso
      (oppositeStepIso n k 1 (by simpa only [Nat.cast_one] using hsign)).symm
    exact fair_odd_prism n hn ho

#print axioms fair_odd_prism
#print axioms fair_odd_generalized_petersen_of_square_one
end GillibertFairTraversal.GeneralizedPetersen
