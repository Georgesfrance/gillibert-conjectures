import FairPairedQuaternionOddPairMix
import FairPairedQuaternionOddPrimePair

namespace GillibertFairTraversal.QuaternionOddSupport
open PairedPrimeRouting QuaternionPrimitive QuaternionPrimePowers QuaternionOddPairTours

set_option maxRecDepth 12000
private theorem escape {p j : Nat} (a b v w : Int)
    (root : (p:Int) ∣ v+w*(j:Int)) (safe : ¬(p:Int) ∣ w*a-v*b) :
    ¬p ∣ (a+b*(j:Int)).natAbs := by
  intro h
  obtain ⟨x,hx⟩ := root
  obtain ⟨y,hy⟩ := (Int.natAbs_dvd_natAbs.mp h : (p:Int) ∣ a+b*(j:Int))
  exact safe ⟨w*y-b*x,by grind only⟩

private theorem avoid_small {p : Nat} (hp : Prime p) (odd : p%2=1) (p3 : p≠3)
    (v : Int) (h : v.natAbs ∣ 72) : ¬(p:Int) ∣ v := by
  intro dv
  have d : p ∣ 72 := Nat.dvd_trans (Int.natAbs_dvd_natAbs.mpr dv) h
  have le := Nat.le_of_dvd (by decide : 0<72) d
  have cert : ∀ i : Fin 73,1<i.val → i.val%2=1 → i.val≠3 → i.val ∣ 72 →
      ∃ t : Fin 73,1<t.val ∧ t.val<i.val ∧ t.val ∣ i.val := by decide
  obtain ⟨t,lo,hi,ht⟩ := cert ⟨p,by omega⟩ hp.1 odd p3 d
  change t.val<p at hi
  rcases hp.2 _ ht with h|h <;> omega

private theorem three_prime : Prime 3 := by
  refine ⟨by decide,fun d hd => ?_⟩
  have := Nat.le_of_dvd (by decide : 0<3) hd
  have := Nat.pos_of_dvd_of_pos hd (by decide : 0<3)
  have ex : d≠2 := by rintro rfl; exact (by decide : ¬2 ∣ 3) hd
  omega

private theorem seven_prime : Prime 7 := by
  refine ⟨by decide,fun d hd => ?_⟩
  have le := Nat.le_of_dvd (by decide : 0<7) hd
  exact (by decide : ∀ i : Fin 8,i.val ∣ 7 → i.val=1 ∨ i.val=7) ⟨d,by omega⟩ hd

theorem three_row (p a b j : Nat) (hp : Prime p) (op : p%2=1)
    (root : p ∣ 2+3*j) (hm : 3≤p^a*3^b) :
    UniformFamily (p^a*3^b) j (by omega) := by
  have p3 : p≠3 := by rintro rfl; have := Nat.mod_eq_zero_of_dvd root; omega
  have odd : (p^a*3^b)%2=1 := by rw [Nat.mul_mod,odd_power p a op,odd_power 3 b (by decide)]
  let g : Fin 3 := if j%2=0 then 0 else 1
  have gs : g=0 ∨ g=1 := by dsimp [g]; split <;> simp
  apply uniform_from_row _ j hm odd g
  · intro i
    rcases (by decide : ∀ k : Fin 3,k=0 ∨ k=1 ∨ k=2) i with rfl|rfl|rfl <;>
      by_cases h : j%2=0 <;> simp only [g,h,if_true,if_false] <;>
      first | rfl | change 1=j%2; omega
  · intro i
    let t := idx g i
    have vp : ¬p ∣ (A t+B t*(j:Int)).natAbs := by
      apply escape (A t) (B t) 2 3 (by exact_mod_cast root)
      apply avoid_small hp op p3
      exact (by decide : ∀ g i, g=0 ∨ g=1 → (3*A (idx g i)-2*B (idx g i)).natAbs ∣ 72) g i gs
    have v3 : ¬3 ∣ (A t+B t*(j:Int)).natAbs := by
      intro h
      obtain ⟨k,hk⟩ := (Int.natAbs_dvd_natAbs.mp h : (3:Int) ∣ A t+B t*(j:Int))
      change A (idx g i)+B (idx g i)*(j:Int)=3*k at hk
      rcases gs with he|he <;> rw [he] at hk <;>
        rcases (by decide : ∀ k : Fin 3,k=0 ∨ k=1 ∨ k=2) i with rfl|rfl|rfl
      · change (-2:Int)+(0)*(j:Int)=3*k at hk; omega
      · change (1:Int)+(0)*(j:Int)=3*k at hk; omega
      · change (1:Int)+(-3)*(j:Int)=3*k at hk; omega
      · change (5:Int)+(6)*(j:Int)=3*k at hk; omega
      · change (-1:Int)+(0)*(j:Int)=3*k at hk; omega
      · change (1:Int)+(3)*(j:Int)=3*k at hk; omega
    have hp3 : Prime 3 := three_prime
    exact ((coprime_of_nondivisor hp vp).pow_left a).mul_left ((coprime_of_nondivisor hp3 v3).pow_left b)

theorem seven_row (q a b j : Nat) (hq : Prime q) (oq : q%2=1) (q3 : q≠3)
    (r7 : 7 ∣ 2+3*j) (rq : q ∣ j) (hj : j%2=1) (hm : 3≤7^a*q^b) :
    UniformFamily (7^a*q^b) j (by omega) := by
  have odd : (7^a*q^b)%2=1 := by rw [Nat.mul_mod,odd_power 7 a (by decide),odd_power q b oq]
  apply uniform_from_row _ j hm odd 2
  · intro i
    rcases (by decide : ∀ k : Fin 3,k=0 ∨ k=1 ∨ k=2) i with rfl|rfl|rfl <;> exact hj.symm
  · intro i
    let t := idx 2 i
    have v7 : ¬7 ∣ (A t+B t*(j:Int)).natAbs := by
      apply escape (A t) (B t) 2 3 (by exact_mod_cast r7)
      exact (by decide : ∀ i, ¬(7:Int) ∣ 3*A (idx 2 i)-2*B (idx 2 i)) i
    have vq : ¬q ∣ (A t+B t*(j:Int)).natAbs := by
      apply escape (A t) (B t) 0 1 (by simpa using Int.ofNat_dvd.mpr rq)
      apply avoid_small hq oq q3
      exact (by decide : ∀ i, (1*A (idx 2 i)-0*B (idx 2 i)).natAbs ∣ 72) i
    exact ((coprime_of_nondivisor seven_prime v7).pow_left a).mul_left ((coprime_of_nondivisor hq vq).pow_left b)

#print axioms three_row
#print axioms seven_row
end GillibertFairTraversal.QuaternionOddSupport