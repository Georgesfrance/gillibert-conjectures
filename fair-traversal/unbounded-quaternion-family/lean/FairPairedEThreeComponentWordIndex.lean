import FairPairedEThreeComponentWordCounts

namespace GillibertFairTraversal.PairedPhysicalLift.EThreeComponent
open PairedPrimeRouting CyclicLift

theorem fin_three_cases (r : Fin 3) : r=0 ∨ r=1 ∨ r=2 := by
  have hh : r.val=0 ∨ r.val=1 ∨ r.val=2 := by have := r.isLt; omega
  rcases hh with h|h|h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

theorem arc_word_get (L : Nat) (r : Fin 3) (t : Nat) (ht : t<L*48-1) :
    (arcWord L r)[t]?=some (rowLetter r (fmod 48 (t+(port r).val) (by decide))).val := by
  rw [arcWord,List.getElem?_map,List.getElem?_range ht]
  rfl

theorem path_word_get_row (L : Nat) (hL : 0<L) (r : Fin 3) (t : Nat) (ht : t+1<L*48) :
    (pathWord L)[r.val*(L*48)+t]?=
      some (rowLetter r (fmod 48 (t+(port r).val) (by decide))).val := by
  have hr : pathWord L=arcWord L 0++([2]++(arcWord L 1++([2]++arcWord L 2))) := by
    simp only [pathWord,List.append_assoc]
  rw [hr]
  rcases fin_three_cases r with rfl|rfl|rfl
  all_goals try simp only [show (0 : Fin 3).val=0 from rfl,show (1 : Fin 3).val=1 from rfl,
    Nat.zero_mul,Nat.zero_add,Nat.one_mul]
  · change (arcWord L 0++([2]++(arcWord L 1++([2]++arcWord L 2))))[t]?=_
    rw [List.getElem?_append_left (by rw [arc_word_length]; omega)]
    exact arc_word_get L 0 t (by omega)
  · change (arcWord L 0++([2]++(arcWord L 1++([2]++arcWord L 2))))[L*48+t]?=_
    rw [List.getElem?_append_right (by rw [arc_word_length]; omega),arc_word_length]
    rw [show L*48+t-(L*48-1)=t+1 by omega]
    rw [List.getElem?_append_right (by simp only [List.length_cons,List.length_nil]; omega)]
    change (arcWord L 1++([2]++arcWord L 2))[t+1-1]?=_
    rw [show t+1-1=t by omega]
    rw [List.getElem?_append_left (by rw [arc_word_length]; omega)]
    exact arc_word_get L 1 t (by omega)
  · change (arcWord L 0++([2]++(arcWord L 1++([2]++arcWord L 2))))[2*(L*48)+t]?=_
    rw [List.getElem?_append_right (by rw [arc_word_length]; omega),arc_word_length]
    rw [show 2*(L*48)+t-(L*48-1)=L*48+t+1 by omega]
    rw [List.getElem?_append_right (by simp only [List.length_cons,List.length_nil]; omega)]
    change (arcWord L 1++([2]++arcWord L 2))[L*48+t+1-1]?=_
    rw [show L*48+t+1-1=L*48+t by omega]
    rw [List.getElem?_append_right (by rw [arc_word_length]; omega),arc_word_length]
    rw [show L*48+t-(L*48-1)=t+1 by omega]
    rw [List.getElem?_append_right (by simp only [List.length_cons,List.length_nil]; omega)]
    change (arcWord L 2)[t+1-1]?=_
    rw [show t+1-1=t by omega]
    exact arc_word_get L 2 t (by omega)

theorem path_word_get_bridge (L : Nat) (hL : 0<L) (r : Fin 3) (h : r.val+1<3) :
    (pathWord L)[r.val*(L*48)+(L*48-1)]?=some 2 := by
  have hr : pathWord L=arcWord L 0++([2]++(arcWord L 1++([2]++arcWord L 2))) := by
    simp only [pathWord,List.append_assoc]
  rw [hr]
  rcases fin_three_cases r with rfl|rfl|rfl
  all_goals try simp only [show (0 : Fin 3).val=0 from rfl,show (1 : Fin 3).val=1 from rfl,
    Nat.zero_mul,Nat.zero_add,Nat.one_mul]
  · change (arcWord L 0++([2]++(arcWord L 1++([2]++arcWord L 2))))[L*48-1]?=_
    rw [List.getElem?_append_right (by rw [arc_word_length]; exact Nat.le_refl _),arc_word_length,Nat.sub_self]
    rfl
  · change (arcWord L 0++([2]++(arcWord L 1++([2]++arcWord L 2))))[L*48+(L*48-1)]?=_
    rw [List.getElem?_append_right (by rw [arc_word_length]; omega),arc_word_length]
    rw [show L*48+(L*48-1)-(L*48-1)=L*48 by omega]
    rw [List.getElem?_append_right (by simp only [List.length_cons,List.length_nil]; omega)]
    change (arcWord L 1++([2]++arcWord L 2))[L*48-1]?=_
    rw [List.getElem?_append_right (by rw [arc_word_length]; exact Nat.le_refl _),arc_word_length,Nat.sub_self]
    rfl
  · omega

#print axioms path_word_get_row
#print axioms path_word_get_bridge
end GillibertFairTraversal.PairedPhysicalLift.EThreeComponent
