import FairPairedBRouteWords
import FairPairedBRowChart

namespace GillibertFairTraversal.PairedBBackwardPath
open PairedPrimeRouting PairedBRowChart CyclicLift

def backLetter (mirror : Bool) (n t : Nat) : Fin 3 :=
  letter24 mirror (fmod 24 (Bport n+23-t%24) (by decide))

theorem letter24_digit : ∀ (mirror : Bool) (i : Fin 24),
    (letter24 mirror i).val=(chosenWord mirror)[i.val]! := by decide

theorem Bback_length (mirror : Bool) (p len : Nat) : (Bback mirror p len).length=len := by
  simp only [Bback,List.length_map,List.length_range]

theorem Barc_length (mirror : Bool) (t n : Nat) : (Barc mirror t n).length=t*24+23 := by
  induction t with
  | zero => simp [Barc,Bback_length]
  | succ t ih =>
    have he : Barc mirror (t+1) n=Bback mirror (Bport n) 24++Barc mirror t n := by
      simp only [Barc,List.replicate_succ,List.flatten_cons,List.append_assoc]
    rw [he,List.length_append,Bback_length,ih]
    omega

theorem Barc_get (mirror : Bool) (t n k : Nat) (hk : k<t*24+23) :
    (Barc mirror t n)[k]?=some (backLetter mirror n k).val := by
  induction t generalizing k with
  | zero =>
    have h : k<23 := by omega
    rw [Barc]
    simp only [List.replicate_zero,List.flatten_nil,List.nil_append]
    rw [Bback,List.getElem?_map,List.getElem?_range h]
    change some ((chosenWord mirror)[(Bport n+23-k)%24]!)=some (backLetter mirror n k).val
    rw [backLetter,letter24_digit]
    have hm : k%24=k := Nat.mod_eq_of_lt (by omega)
    simp only [hm,fmod]
  | succ t ih =>
    have he : Barc mirror (t+1) n=Bback mirror (Bport n) 24++Barc mirror t n := by
      simp only [Barc,List.replicate_succ,List.flatten_cons,List.append_assoc]
    rw [he]
    by_cases h : k<24
    · rw [List.getElem?_append_left (by rw [Bback_length]; exact h),Bback,
        List.getElem?_map,List.getElem?_range h]
      change some ((chosenWord mirror)[(Bport n+23-k)%24]!)=some (backLetter mirror n k).val
      rw [backLetter,letter24_digit]
      simp only [Nat.mod_eq_of_lt h,fmod]
    · rw [List.getElem?_append_right (by rw [Bback_length]; omega),Bback_length]
      rw [ih (k-24) (by omega)]
      have hm : (k-24)%24=k%24 := by omega
      simp only [backLetter,hm]

theorem Bchain_length (mirror : Bool) (t s : Nat) :
    (Bchain mirror t s).length=(s+1)*((t+1)*24)-1 := by
  induction s with
  | zero => simp only [Bchain,Barc_length]; omega
  | succ s ih =>
    simp only [Bchain,List.length_append,List.length_cons,List.length_nil,ih,Barc_length]
    rw [Nat.succ_mul (s+1) ((t+1)*24)]
    have hp : 0<(s+1)*((t+1)*24) := Nat.mul_pos (by omega) (by omega)
    omega

theorem Bchain_get_row (mirror : Bool) (t s n k : Nat) (hn : n≤s)
    (hk : k+1<(t+1)*24) :
    (Bchain mirror t s)[n*((t+1)*24)+k]?=some (backLetter mirror n k).val := by
  induction s with
  | zero =>
    have hz : n=0 := by omega
    subst n
    simp only [Bchain,Nat.zero_mul,Nat.zero_add]
    exact Barc_get mirror t 0 k (by omega)
  | succ s ih =>
    rw [Bchain,List.append_assoc]
    by_cases h : n≤s
    · have hh := Nat.mul_le_mul_right ((t+1)*24) h
      have hlt : n*((t+1)*24)+k<(Bchain mirror t s).length := by
        rw [Bchain_length,Nat.succ_mul s ((t+1)*24)]
        omega
      rw [List.getElem?_append_left hlt]
      exact ih h
    · have he : n=s+1 := by omega
      subst n
      rw [List.getElem?_append_right (by rw [Bchain_length]; omega),Bchain_length]
      rw [show (s+1)*((t+1)*24)+k-((s+1)*((t+1)*24)-1)=k+1 by
        have hh : 0<(s+1)*((t+1)*24) := Nat.mul_pos (by omega) (by omega)
        omega]
      rw [List.getElem?_append_right (by simp only [List.length_cons,List.length_nil]; omega)]
      change (Barc mirror t (s+1))[k+1-1]?=_
      rw [show k+1-1=k by omega]
      exact Barc_get mirror t (s+1) k (by omega)

theorem Bchain_get_bridge (mirror : Bool) (t s n : Nat) (hn : n<s) :
    (Bchain mirror t s)[n*((t+1)*24)+((t+1)*24-1)]?=some 1 := by
  induction s with
  | zero => omega
  | succ s ih =>
    rw [Bchain,List.append_assoc]
    by_cases h : n<s
    · have hh := Nat.mul_le_mul_right ((t+1)*24) (show n+1≤s by omega)
      rw [Nat.add_mul,Nat.one_mul] at hh
      have hlt : n*((t+1)*24)+((t+1)*24-1)<(Bchain mirror t s).length := by
        rw [Bchain_length,Nat.succ_mul s ((t+1)*24)]
        omega
      rw [List.getElem?_append_left hlt]
      exact ih h
    · have he : n=s := by omega
      subst n
      have heq : s*((t+1)*24)+((t+1)*24-1)=(Bchain mirror t s).length := by
        rw [Bchain_length,Nat.succ_mul s ((t+1)*24)]
        omega
      rw [heq,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
      rfl

#print axioms Barc_get
#print axioms Bchain_get_row
#print axioms Bchain_get_bridge
end GillibertFairTraversal.PairedBBackwardPath
