import Init

namespace GillibertFairTraversal.FiniteBlockWord

def chain {C : Type} (word : Nat → List C) (join : Nat → C) : Nat → List C
  | 0 => word 0
  | s+1 => chain word join s++[join s]++word (s+1)

theorem chain_length {C : Type} (word : Nat → List C) (join : Nat → C)
    (b : Nat) (hb : 0<b) (hlen : ∀ n,(word n).length=b-1) (s : Nat) :
    (chain word join s).length=(s+1)*b-1 := by
  induction s with
  | zero => simpa only [chain,Nat.zero_add,Nat.one_mul] using hlen 0
  | succ s ih =>
    simp only [chain,List.length_append,List.length_cons,List.length_nil,ih,hlen]
    rw [Nat.succ_mul (s+1) b]
    have hp : 0<(s+1)*b := Nat.mul_pos (by omega) hb
    omega

theorem chain_get_row {C : Type} (word : Nat → List C) (join : Nat → C)
    (b : Nat) (hb : 0<b) (hlen : ∀ n,(word n).length=b-1)
    (s n k : Nat) (hn : n≤s) (hk : k+1<b) :
    (chain word join s)[n*b+k]?=(word n)[k]? := by
  induction s with
  | zero =>
    have hz : n=0 := by omega
    subst n
    simp only [chain,Nat.zero_mul,Nat.zero_add]
  | succ s ih =>
    rw [chain,List.append_assoc]
    by_cases h : n≤s
    · have hh := Nat.mul_le_mul_right b h
      have hlt : n*b+k<(chain word join s).length := by
        rw [chain_length word join b hb hlen,Nat.succ_mul s b]
        omega
      rw [List.getElem?_append_left hlt]
      exact ih h
    · have he : n=s+1 := by omega
      subst n
      rw [List.getElem?_append_right (by rw [chain_length word join b hb hlen]; omega),
        chain_length word join b hb hlen]
      rw [show (s+1)*b+k-((s+1)*b-1)=k+1 by have := Nat.mul_pos (show 0<s+1 by omega) hb; omega]
      rw [List.getElem?_append_right (by simp only [List.length_cons,List.length_nil]; omega)]
      simp only [List.length_cons,List.length_nil]
      rw [show k+1-1=k by omega]

theorem chain_get_bridge {C : Type} (word : Nat → List C) (join : Nat → C)
    (b : Nat) (hb : 0<b) (hlen : ∀ n,(word n).length=b-1)
    (s n : Nat) (hn : n<s) :
    (chain word join s)[n*b+(b-1)]?=some (join n) := by
  induction s with
  | zero => omega
  | succ s ih =>
    rw [chain,List.append_assoc]
    by_cases h : n<s
    · have hh := Nat.mul_le_mul_right b (show n+1≤s by omega)
      rw [Nat.add_mul,Nat.one_mul] at hh
      have hlt : n*b+(b-1)<(chain word join s).length := by
        rw [chain_length word join b hb hlen,Nat.succ_mul s b]
        omega
      rw [List.getElem?_append_left hlt]
      exact ih h
    · have he : n=s := by omega
      subst n
      have heq : s*b+(b-1)=(chain word join s).length := by
        rw [chain_length word join b hb hlen,Nat.succ_mul s b]
        omega
      rw [heq,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
      rfl

theorem chain_count_cut {C : Type} [DecidableEq C] (word : Nat → List C) (join cut : Nat → C)
    (A : Nat) (c : C) (hword : ∀ n,(word n).count c+(if cut n=c then 1 else 0)=A)
    (s : Nat) :
    (chain word join s).count c+((List.range (s+1)).map cut).count c=
      (s+1)*A+((List.range s).map join).count c := by
  induction s with
  | zero => simpa only [chain,List.range_succ,List.range_zero,List.map_nil,List.map_append,
      List.map_cons,List.nil_append,List.count_cons,List.count_nil,Nat.add_zero,Nat.zero_add,
      Nat.one_mul,beq_iff_eq] using hword 0
  | succ s ih =>
    have hh := hword (s+1)
    have hc : ((List.range (s+1+1)).map cut)=((List.range (s+1)).map cut)++[cut (s+1)] := by
      rw [List.range_succ (n:=s+1),List.map_append]
      rfl
    have hj : ((List.range (s+1)).map join)=((List.range s).map join)++[join s] := by
      rw [List.range_succ (n:=s),List.map_append]
      rfl
    rw [chain,hc,hj]
    simp only [List.count_append,List.count_cons,List.count_nil,Nat.zero_add]
    rw [Nat.succ_mul (s+1) A]
    by_cases hcut : cut (s+1)=c <;> by_cases hjoin : join s=c <;>
      simp [hcut,hjoin] at hh ⊢ <;> omega

#print axioms chain_get_row
#print axioms chain_get_bridge
#print axioms chain_count_cut
end GillibertFairTraversal.FiniteBlockWord
