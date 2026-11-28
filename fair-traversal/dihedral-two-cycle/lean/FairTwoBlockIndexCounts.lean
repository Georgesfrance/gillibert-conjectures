import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card
import Lean.Elab.Tactic.Omega

/-! SOURCE ONLY. Exact finite-index decomposition for two N-vertex
blocks, separated by the single step at index N-1. -/
namespace GillibertFairTraversal

def firstBlockStep (N : ℕ) (hN : 2 ≤ N) (j : Fin (N-1)) : Fin (2*N-1) :=
  ⟨j.val,by have := j.isLt; omega⟩

def secondBlockStep (N : ℕ) (hN : 2 ≤ N) (j : Fin (N-1)) : Fin (2*N-1) :=
  ⟨N+j.val,by have := j.isLt; omega⟩

def middleBlockStep (N : ℕ) (hN : 2 ≤ N) : Fin (2*N-1) := ⟨N-1,by omega⟩

theorem card_filter_two_blocks (N : ℕ) (hN : 2 ≤ N)
    (P : Fin (2*N-1) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card=
      (Finset.univ.filter fun j : Fin (N-1) => P (firstBlockStep N hN j)).card+
      (if P (middleBlockStep N hN) then 1 else 0)+
      (Finset.univ.filter fun j : Fin (N-1) => P (secondBlockStep N hN j)).card := by
  classical
  let L := Finset.univ.filter fun i : Fin (2*N-1) => P i ∧ i.val < N-1
  let M := ({middleBlockStep N hN} : Finset (Fin (2*N-1))).filter P
  let R := Finset.univ.filter fun i : Fin (2*N-1) => P i ∧ N ≤ i.val
  have hLM : Disjoint L M := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨_,hPi,hsmall⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj,_⟩ := Finset.mem_filter.mp hj
    have he := Finset.mem_singleton.mp hj
    subst i
    change N-1 < N-1 at hsmall
    omega
  have hLR : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨_,_,hsmall⟩ := Finset.mem_filter.mp hi
    obtain ⟨_,_,hlarge⟩ := Finset.mem_filter.mp hj
    omega
  have hMR : Disjoint M R := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨hi,_⟩ := Finset.mem_filter.mp hi
    have he := Finset.mem_singleton.mp hi
    subst i
    have hlarge := (Finset.mem_filter.mp hj).2.2
    change N ≤ N-1 at hlarge
    omega
  have hUnion : L ∪ M ∪ R=Finset.univ.filter P := by
    ext i
    simp only [L,M,R,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,
      true_and,Finset.mem_singleton,Fin.ext_iff,middleBlockStep]
    have hi := i.isLt
    by_cases hPi : P i <;> simp [hPi] <;> omega
  have hL : L.card=(Finset.univ.filter fun j : Fin (N-1) => P (firstBlockStep N hN j)).card := by
    refine Finset.card_bij (fun i hi => (⟨i.val,(Finset.mem_filter.mp hi).2.2⟩ : Fin (N-1))) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩
    · intro i hi j hj he
      exact Fin.ext (congrArg (fun z : Fin (N-1) => z.val) he)
    · intro j hj
      refine ⟨firstBlockStep N hN j,?_,?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2,j.isLt⟩
      · apply Fin.ext; rfl
  have hM : M.card=if P (middleBlockStep N hN) then 1 else 0 := by
    by_cases h : P (middleBlockStep N hN) <;> simp [M,Finset.filter_singleton,h]
  have hR : R.card=(Finset.univ.filter fun j : Fin (N-1) => P (secondBlockStep N hN j)).card := by
    refine Finset.card_bij (fun i hi => (⟨i.val-N,by
      have hi0 := i.isLt
      have hi1 : N ≤ i.val := (Finset.mem_filter.mp hi).2.2
      omega⟩ : Fin (N-1))) ?_ ?_ ?_
    · intro i hi
      have he : secondBlockStep N hN ⟨i.val-N,by
          have hi0 := i.isLt
          have hi1 : N ≤ i.val := (Finset.mem_filter.mp hi).2.2
          omega⟩=i := by
        apply Fin.ext
        have hi1 : N ≤ i.val := (Finset.mem_filter.mp hi).2.2
        change N+(i.val-N)=i.val
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        simpa only [he] using (Finset.mem_filter.mp hi).2.1⟩
    · intro i hi j hj he
      have hii : N ≤ i.val := (Finset.mem_filter.mp hi).2.2
      have hjj : N ≤ j.val := (Finset.mem_filter.mp hj).2.2
      have hh := congrArg (fun z : Fin (N-1) => z.val) he
      change i.val-N=j.val-N at hh
      apply Fin.ext
      omega
    · intro j hj
      refine ⟨secondBlockStep N hN j,?_,?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2,by
          change N ≤ N+j.val; omega⟩
      · apply Fin.ext
        change N+j.val-N=j.val
        omega
  rw [← hUnion,Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hLR,hMR⟩),
    Finset.card_union_of_disjoint hLM,hL,hM,hR]

#print axioms card_filter_two_blocks
end GillibertFairTraversal
