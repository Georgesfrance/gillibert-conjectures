import FairGeneralizedPetersenCRT

namespace GillibertFairTraversal.GeneralizedPetersen

def splitLeft (n k : ℕ) : ℕ := n.gcd (k-1)
def splitRight (n k : ℕ) : ℕ := n.gcd (k+1)

theorem split_coprime (n k : ℕ) (hn : Odd n) (hk : 0 < k) :
    (splitLeft n k).Coprime (splitRight n k) := by
  let r := splitLeft n k
  let s := splitRight n k
  let g := r.gcd s
  have hgn : g ∣ n :=
    dvd_trans (Nat.gcd_dvd_left r s) (Nat.gcd_dvd_left n (k-1))
  have hga : g ∣ k-1 :=
    dvd_trans (Nat.gcd_dvd_left r s) (Nat.gcd_dvd_right n (k-1))
  have hgb : g ∣ k+1 :=
    dvd_trans (Nat.gcd_dvd_right r s) (Nat.gcd_dvd_right n (k+1))
  have hg₂ : g ∣ 2 := by
    obtain ⟨u,hu⟩ := hga
    obtain ⟨v,hv⟩ := hgb
    refine ⟨v-u,?_⟩
    rw [Nat.mul_sub_left_distrib,← hv,← hu]
    omega
  have hc : n.Coprime 2 := Nat.coprime_two_right.mpr hn
  have hg₁ : g ∣ 1 := by
    have h := Nat.dvd_gcd hgn hg₂
    simpa only [hc.gcd_eq_one] using h
  change g=1
  exact Nat.dvd_one.mp hg₁

theorem split_odd_left (n k : ℕ) (hn : Odd n) : Odd (splitLeft n k) := by
  have hc : n.Coprime 2 := Nat.coprime_two_right.mpr hn
  have hr : (splitLeft n k).Coprime 2 :=
    Nat.Coprime.of_dvd_left (Nat.gcd_dvd_left n (k-1)) hc
  exact Nat.coprime_two_right.mp hr

theorem split_odd_right (n k : ℕ) (hn : Odd n) : Odd (splitRight n k) := by
  have hc : n.Coprime 2 := Nat.coprime_two_right.mpr hn
  have hs : (splitRight n k).Coprime 2 :=
    Nat.Coprime.of_dvd_left (Nat.gcd_dvd_left n (k+1)) hc
  exact Nat.coprime_two_right.mp hs

theorem split_product (n k : ℕ) (hn : Odd n) (hk : 0 < k)
    (hsq : (k : ZMod n)^2=1) : splitLeft n k * splitRight n k=n := by
  have hz : (((k-1)*(k+1) : ℕ) : ZMod n)=0 := by
    calc
      _ = (k : ZMod n)^2-1 := by
        rw [Nat.cast_mul,Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_add,Nat.cast_one]
        ring
      _ = 0 := by rw [hsq,sub_self]
  have hab : n ∣ (k-1)*(k+1) := (ZMod.natCast_eq_zero_iff _ _).mp hz
  have hleft : splitLeft n k * splitRight n k ∣ n :=
    (split_coprime n k hn hk).mul_dvd_of_dvd_of_dvd
      (Nat.gcd_dvd_left n (k-1)) (Nat.gcd_dvd_left n (k+1))
  have hright : n ∣ splitLeft n k * splitRight n k :=
    Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr hab
  exact Nat.dvd_antisymm hleft hright

theorem split_crt_step (n k : ℕ) (hn : Odd n) (hk : 0 < k) :
    ZMod.chineseRemainder (split_coprime n k hn hk)
      (k : ZMod (splitLeft n k * splitRight n k))=(1,-1) := by
  rw [map_natCast]
  apply Prod.ext
  · change (k : ZMod (splitLeft n k))=1
    have hz : ((k-1 : ℕ) : ZMod (splitLeft n k))=0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.gcd_dvd_right n (k-1))
    have he : ((k-1 : ℕ) : ZMod (splitLeft n k))+1=(k : ZMod (splitLeft n k)) := by
      have h := congrArg (fun x : ℕ => (x : ZMod (splitLeft n k)))
        (Nat.sub_add_cancel (show 1 ≤ k by omega))
      simpa only [Nat.cast_add,Nat.cast_one] using h
    simpa only [hz,zero_add] using he.symm
  · change (k : ZMod (splitRight n k))= -1
    have hz : ((k+1 : ℕ) : ZMod (splitRight n k))=0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.gcd_dvd_right n (k+1))
    have he : (k : ZMod (splitRight n k))+1=0 := by
      simpa only [Nat.cast_add,Nat.cast_one] using hz
    linear_combination he

#print axioms split_coprime
#print axioms split_product
#print axioms split_crt_step
end GillibertFairTraversal.GeneralizedPetersen
