import FairOddGPCRTGlobalOrder

/-! Actual global path construction. The bijective vertex order comes
from the proved band partition and actual cut orders. Its bridges are
outer edges at phases c=a, not phase-zero identifications. -/
namespace GillibertFairTraversal.OddGPCRT
open SimpleGraph
open CyclicVoltage

def tripleIndex (q s : ℕ) (i : Fin (s*6)) : Fin (s*6+q*(s*4)) :=
  finSumFinEquiv (Sum.inl i)

def pairIndex (q s : ℕ) (j : Fin q) (i : Fin (s*4)) : Fin (s*6+q*(s*4)) :=
  finSumFinEquiv (Sum.inr (finProdFinEquiv (j,i)))

theorem tripleIndex_val (q s : ℕ) (i : Fin (s*6)) : (tripleIndex q s i).val=i.val := rfl

theorem pairIndex_val (q s : ℕ) (j : Fin q) (i : Fin (s*4)) :
    (pairIndex q s j i).val=s*6+(i.val+(s*4)*j.val) := rfl

theorem globalHighOrder_tripleIndex (q s : ℕ) (hs0 : 0 < s) (hs : Odd s)
    (i : Fin (s*6)) :
    globalHighOrder q s hs0 hs (tripleIndex q s i)=
      (tripleCutOrder (2*q+3) s (by omega) hs0 hs 0 i).val :=
  globalHighOrder_triple q s hs0 hs i

theorem globalHighOrder_pairIndex (q s : ℕ) (hs0 : 0 < s) (hs : Odd s)
    (j : Fin q) (i : Fin (s*4)) :
    globalHighOrder q s hs0 hs (pairIndex q s j i)=
      (pairBlockOrder q s hs0 hs j i).val :=
  globalHighOrder_pair q s hs0 hs j i

theorem bridge_triple_pair (q s : ℕ) (hq : 0 < q) (hs0 : 0 < s) (hs : Odd s) :
    (graph (2*q+3) s).Adj
      (tripleCutOrder (2*q+3) s (by omega) hs0 hs 0 ⟨s*6-1,by omega⟩).val
      (pairBlockOrder q s hs0 hs ⟨0,hq⟩ ⟨0,by omega⟩).val := by
  rw [tripleCutOrder_last,pairBlockOrder_first]
  convert outer_forward_adj (2*q+3) s (by omega)
    (1 : ZMod (2*q+3)) (1 : ZMod s) using 1 <;> norm_num

theorem bridge_pair_pair (q s : ℕ) (hs0 : 0 < s) (hs : Odd s)
    (j j' : Fin q) (hjj : j'.val=j.val+1) :
    (graph (2*q+3) s).Adj
      (pairBlockOrder q s hs0 hs j ⟨s*4-1,by omega⟩).val
      (pairBlockOrder q s hs0 hs j' ⟨0,by omega⟩).val := by
  rw [pairBlockOrder_last,pairBlockOrder_first]
  have hx : ((2*(j'.val+1) : ℕ) : ZMod (2*q+3))=
      ((2*(j.val+1) : ℕ) : ZMod (2*q+3))+1+1 := by
    rw [hjj]
    push_cast
    ring
  have hy : ((2*(j'.val+1) : ℕ) : ZMod s)=
      ((2*(j.val+1) : ℕ) : ZMod s)+1+1 := by
    rw [hjj]
    push_cast
    ring
  rw [hx,hy]
  exact outer_forward_adj (2*q+3) s (by omega)
    (((2*(j.val+1) : ℕ) : ZMod (2*q+3))+1)
    (((2*(j.val+1) : ℕ) : ZMod s)+1)

theorem globalHighOrder_consecutive (q s : ℕ) (hs0 : 0 < s) (hs : Odd s)
    (k : ℕ) (hk : k+1 < s*6+q*(s*4)) :
    (graph (2*q+3) s).Adj (globalHighOrder q s hs0 hs ⟨k,by omega⟩)
      (globalHighOrder q s hs0 hs ⟨k+1,hk⟩) := by
  let A := s*6
  let D := s*4
  have hA : 0 < A := by dsimp [A]; omega
  have hD : 0 < D := by dsimp [D]; omega
  have hD2 : 2 ≤ D := by dsimp [D]; omega
  have hkN : k+1 < A+q*D := hk
  by_cases hfirst : k < A
  · by_cases hnext : k+1 < A
    · let i : Fin (s*6) := ⟨k,hfirst⟩
      let i' : Fin (s*6) := ⟨k+1,hnext⟩
      have hi : tripleIndex q s i=(⟨k,by omega⟩ : Fin (s*6+q*(s*4))) := by
        apply Fin.ext
        rfl
      have hi' : tripleIndex q s i'=(⟨k+1,hk⟩ : Fin (s*6+q*(s*4))) := by
        apply Fin.ext
        rfl
      rw [← hi,← hi',globalHighOrder_tripleIndex,globalHighOrder_tripleIndex]
      exact tripleCutOrder_consecutive (2*q+3) s (by omega) hs0 hs 0 k hnext
    · have hboundary : k+1=A := by omega
      have hq : 0 < q := by
        by_contra h
        have hq0 : q=0 := by omega
        rw [hq0,Nat.zero_mul] at hkN
        omega
      have hi : tripleIndex q s ⟨s*6-1,by omega⟩=
          (⟨k,by omega⟩ : Fin (s*6+q*(s*4))) := by
        apply Fin.ext
        change s*6-1=k
        change k+1=s*6 at hboundary
        omega
      have hi' : pairIndex q s ⟨0,hq⟩ ⟨0,by omega⟩=
          (⟨k+1,hk⟩ : Fin (s*6+q*(s*4))) := by
        apply Fin.ext
        change s*6+(0+(s*4)*0)=k+1
        change k+1=s*6 at hboundary
        omega
      rw [← hi,← hi',globalHighOrder_tripleIndex,globalHighOrder_pairIndex]
      exact bridge_triple_pair q s hq hs0 hs
  · have hstart : A ≤ k := by omega
    let l := k-A
    have hl : A+l=k := by dsimp [l]; omega
    have hlN : l+1 < q*D := by omega
    let j : Fin q := ⟨l/D,quotient_lt_of_index_lt l q D hD (by omega)⟩
    let i : Fin (s*4) := ⟨l%D,Nat.mod_lt _ hD⟩
    have hi : pairIndex q s j i=(⟨k,by omega⟩ : Fin (s*6+q*(s*4))) := by
      apply Fin.ext
      change A+(l%D+D*(l/D))=k
      have hm := Nat.mod_add_div l D
      omega
    rcases successor_quotient_remainder l D hD2 with
      ⟨hinside,hdiv,hrem⟩ | ⟨hlast,hdiv,hrem⟩
    · let i' : Fin (s*4) := ⟨i.val+1,hinside⟩
      have hi' : pairIndex q s j i'=(⟨k+1,hk⟩ : Fin (s*6+q*(s*4))) := by
        apply Fin.ext
        change A+(l%D+1+D*(l/D))=k+1
        have hm := Nat.mod_add_div l D
        omega
      rw [← hi,← hi',globalHighOrder_pairIndex,globalHighOrder_pairIndex]
      exact pairBlockOrder_consecutive q s hs0 hs j i.val hinside
    · have hj' : l/D+1 < q := by
        rw [← hdiv]
        exact quotient_lt_of_index_lt (l+1) q D hD hlN
      let j' : Fin q := ⟨j.val+1,hj'⟩
      have hiLast : i=(⟨s*4-1,by omega⟩ : Fin (s*4)) := by
        apply Fin.ext
        change l%D=D-1
        omega
      have hi' : pairIndex q s j' ⟨0,by omega⟩=
          (⟨k+1,hk⟩ : Fin (s*6+q*(s*4))) := by
        apply Fin.ext
        change A+(0+D*(l/D+1))=k+1
        rw [Nat.mul_add,Nat.mul_one]
        have hm := Nat.mod_add_div l D
        omega
      rw [← hi,hiLast,← hi',globalHighOrder_pairIndex,globalHighOrder_pairIndex]
      exact bridge_pair_pair q s hs0 hs j j' rfl

noncomputable def globalHighWalk (q s : ℕ) (hs0 : 0 < s) (hs : Odd s) :
    Σ a : Vertex (2*q+3) s,Σ b : Vertex (2*q+3) s,(graph (2*q+3) s).Walk a b :=
  enumerationWalk (graph (2*q+3) s) (by omega : 0 < s*6+q*(s*4))
    (globalHighOrder q s hs0 hs) (globalHighOrder_consecutive q s hs0 hs)

theorem globalHighWalk_isHamiltonian (q s : ℕ) (hs0 : 0 < s) (hs : Odd s) :
    (globalHighWalk q s hs0 hs).2.2.IsHamiltonian :=
  enumerationWalk_isHamiltonian (graph (2*q+3) s) _ _ _

theorem exists_actual_odd_crt_hamiltonian_path (r s : ℕ)
    (hr : 3 ≤ r) (hro : Odd r) (hs0 : 0 < s) (hs : Odd s) :
    ∃ (a b : Vertex r s) (p : (graph r s).Walk a b),p.IsHamiltonian := by
  obtain ⟨v,hv⟩ := hro
  have hrq : r=2*(v-1)+3 := by omega
  rw [hrq]
  let p := globalHighWalk (v-1) s hs0 hs
  exact ⟨p.1,p.2.1,p.2.2,globalHighWalk_isHamiltonian _ _ _ _⟩

#print axioms bridge_triple_pair
#print axioms bridge_pair_pair
#print axioms globalHighOrder_consecutive
#print axioms globalHighWalk_isHamiltonian
#print axioms exists_actual_odd_crt_hamiltonian_path
end GillibertFairTraversal.OddGPCRT
