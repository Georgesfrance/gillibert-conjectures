import FairPairedPhysicalProjection

namespace GillibertFairTraversal.PairedPrimeRouting

def encode48 (x : Physical 2) : Fin 48 := by
  refine ⟨code 2 x.val,?_⟩
  obtain ⟨⟨r,h,b⟩,hr,hh⟩ := x
  change r < 4 at hr
  change h < 6 at hh
  cases b <;> simp [code] <;> omega

def decode48 (i : Fin 48) : Physical 2 :=
  ⟨(i.val/12,(i.val/2)%6,i.val%2 == 1),by
    constructor
    · change i.val/12 < 4
      have := i.isLt
      omega
    · exact Nat.mod_lt _ (by decide)⟩

theorem decode_encode48 (x : Physical 2) : decode48 (encode48 x) = x := by
  obtain ⟨⟨r,h,b⟩,hr,hh⟩ := x
  change h < 6 at hh
  apply Subtype.ext
  cases b <;> simp [encode48,decode48,code] <;> omega

theorem encode_decode48 (i : Fin 48) : encode48 (decode48 i) = i := by
  apply Fin.ext
  simp only [encode48,decode48,code]
  by_cases h : i.val%2=1 <;> simp [h] <;> omega

def at48 (table : List Nat) (i : Fin 48) := Fin.ofNat 48 (table[i.val]!)
def letter48 (s : String) (i : Fin 48) := Fin.ofNat 3 ((digits s)[i.val]!)
def next48 (i : Fin 48) := Fin.ofNat 48 (i.val+1)

def ChartFor (j : Nat) (s : String) : Prop :=
  ∃ base : Fin 48 → Physical 2,
    base 0 = decode48 0 ∧ (∀ i k, base i=base k → i=k) ∧
    (∀ v, ∃ i, base i=v) ∧
    (∀ i, physicalStep 2 j (by decide) false (base i) (letter48 s i) = base (next48 i))

private def checked (j : Nat) (s : String) (table : List Nat × List Nat) :=
  let pos := at48 table.1
  let inv := at48 table.2
  pos 0 == 0 && (List.finRange 48).all fun i =>
    inv (pos i) == i && pos (inv i) == i &&
      code 2 (step 2 j false (decode48 (pos i)).val (letter48 s i).val) == (pos (next48 i)).val

private theorem chart_of_table (j : Nat) (s : String) (table : List Nat × List Nat)
    (h : checked j s table = true) : ChartFor j s := by
  let pos := at48 table.1
  let inv := at48 table.2
  simp only [checked,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at h
  have row (i : Fin 48) := h.2 i (by simp)
  refine ⟨fun i => decode48 (pos i),?_,?_,?_,?_⟩
  · exact congrArg decode48 h.1
  · intro a b he
    have hh := congrArg encode48 he
    simp only [encode_decode48] at hh
    exact (row a).1.1.symm.trans ((congrArg inv hh).trans (row b).1.1)
  · intro v
    refine ⟨inv (encode48 v),?_⟩
    change decode48 (at48 table.1 (at48 table.2 (encode48 v))) = v
    rw [(row (encode48 v)).1.2,decode_encode48]
  · intro i
    apply (fun {x y : Physical 2} (hh : encode48 x = encode48 y) =>
      (decode_encode48 x).symm.trans ((congrArg decode48 hh).trans (decode_encode48 y)))
    rw [encode_decode48]
    exact Fin.ext (row i).2

private def tableC0 : List Nat × List Nat :=
  ([0,1,2,3,4,5,6,7,8,9,10,11,46,47,36,37,38,15,14,39,40,41,42,43,30,31,32,33,34,35,24,25,26,27,28,29,16,17,18,19,20,45,44,21,22,23,12,13],
   [0,1,2,3,4,5,6,7,8,9,10,11,46,47,18,17,36,37,38,39,40,43,44,45,30,31,32,33,34,35,24,25,26,27,28,29,14,15,16,19,20,21,22,23,42,41,12,13])

private def tableE0 : List Nat × List Nat :=
  ([0,1,2,3,4,41,40,5,6,7,8,33,34,35,24,37,36,25,26,27,28,17,18,19,20,45,44,21,22,23,12,13,14,39,38,15,16,29,30,43,42,31,32,9,10,47,46,11],
   [0,1,2,3,4,7,8,9,10,43,44,47,30,31,32,35,36,21,22,23,24,27,28,29,14,17,18,19,20,37,38,41,42,11,12,13,16,15,34,33,6,5,40,39,26,25,46,45])

private def tableE1 : List Nat × List Nat :=
  ([0,1,2,3,4,47,46,5,6,7,8,27,28,29,30,37,36,31,32,33,34,17,18,19,20,39,38,21,22,23,12,13,14,45,44,15,16,35,24,43,42,25,26,9,10,41,40,11],
   [0,1,2,3,4,7,8,9,10,43,44,47,30,31,32,35,36,21,22,23,24,27,28,29,38,41,42,11,12,13,14,17,18,19,20,37,16,15,26,25,46,45,40,39,34,33,6,5])

private def tableH11 : List Nat × List Nat :=
  ([0,1,2,3,4,5,46,47,36,37,30,31,32,33,34,35,24,43,44,45,14,15,16,17,18,19,20,21,38,39,40,41,42,25,26,27,28,29,22,23,12,13,6,7,8,9,10,11],
   [0,1,2,3,4,5,42,43,44,45,46,47,40,41,20,21,22,23,24,25,26,27,38,39,16,33,34,35,36,37,10,11,12,13,14,15,8,9,28,29,30,31,32,17,18,19,6,7])

private def tableH21 : List Nat × List Nat :=
  ([0,1,2,3,4,47,46,5,6,13,12,7,8,27,28,23,22,29,30,37,36,31,32,33,34,35,24,43,44,45,14,15,16,17,18,19,20,21,38,39,40,41,42,25,26,9,10,11],
   [0,1,2,3,4,7,8,11,12,45,46,47,10,9,30,31,32,33,34,35,36,37,16,15,26,43,44,13,14,17,18,21,22,23,24,25,20,19,38,39,40,41,42,27,28,29,6,5])

private def tableH31 : List Nat × List Nat :=
  ([0,1,2,3,4,5,46,47,36,31,32,33,34,35,24,43,44,45,14,15,16,17,18,19,20,21,22,29,30,37,38,39,40,41,42,25,26,27,28,23,12,13,6,7,8,9,10,11],
   [0,1,2,3,4,5,42,43,44,45,46,47,40,41,18,19,20,21,22,23,24,25,26,39,14,35,36,37,38,27,28,9,10,11,12,13,8,29,30,31,32,33,34,15,16,17,6,7])

theorem six_physical_base_charts :
    ChartFor 0 C ∧ ChartFor 0 E ∧ ChartFor 1 E ∧ ChartFor 1 H1 ∧ ChartFor 1 H2 ∧ ChartFor 1 H3 := by
  exact ⟨chart_of_table 0 C tableC0 (by decide),
    chart_of_table 0 E tableE0 (by decide),
    chart_of_table 1 E tableE1 (by decide),
    chart_of_table 1 H1 tableH11 (by decide),
    chart_of_table 1 H2 tableH21 (by decide),
    chart_of_table 1 H3 tableH31 (by decide)⟩

#print axioms six_physical_base_charts
end GillibertFairTraversal.PairedPrimeRouting
