import FairTwoStagePairEnumeration
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-! SOURCE ONLY. All actual consecutive indices of a paired block order,
split into local pairs, local phase edges, and bridges. -/
namespace GillibertFairTraversal

abbrev PairedEdgeIndex (A B : ℕ) :=
  (Fin A × Fin B) ⊕ ((Fin A × Fin (B-1)) ⊕ Fin (A-1))

def pairedEdgeStart (A B : ℕ) (hA : 0 < A) (hB : 0 < B) :
    PairedEdgeIndex A B → Fin (A*(B*2))
  | .inl (i,j) => pairedBlockIndex i j 0
  | .inr (.inl (i,j)) => pairedBlockIndex i ⟨j.val,by have := j.isLt; omega⟩ 1
  | .inr (.inr i) => pairedBlockIndex ⟨i.val,by have := i.isLt; omega⟩ ⟨B-1,by omega⟩ 1

theorem pairedEdgeStart_before_last (A B : ℕ) (hA : 0 < A) (hB : 0 < B)
    (z : PairedEdgeIndex A B) : (pairedEdgeStart A B hA hB z).val+1 < A*(B*2) := by
  rcases z with ⟨i,j⟩ | (⟨i,j⟩ | i)
  · have hi := i.isLt
    have hj := j.isLt
    change (0+2*j.val)+(B*2)*i.val+1 < A*(B*2)
    have hh := Nat.mul_le_mul_left (B*2) (show i.val+1 ≤ A by omega)
    nlinarith
  · have hi := i.isLt
    have hj := j.isLt
    have hj' : j.val+2 ≤ B := by omega
    change (1+2*j.val)+(B*2)*i.val+1 < A*(B*2)
    have hh := Nat.mul_le_mul_left (B*2) (show i.val+1 ≤ A by omega)
    nlinarith
  · have hi := i.isLt
    change (1+2*(B-1))+(B*2)*i.val+1 < A*(B*2)
    have hh := Nat.mul_le_mul_left (B*2) (show i.val+2 ≤ A by omega)
    have hb : B-1+1=B := by omega
    nlinarith

theorem pairedEdgeStart_injective (A B : ℕ) (hA : 0 < A) (hB : 0 < B) :
    Function.Injective (pairedEdgeStart A B hA hB) := by
  intro x y he
  have hp : ∀ (i i' : Fin A) (j j' : Fin B) (r r' : Fin 2),
      pairedBlockIndex i j r=pairedBlockIndex i' j' r' →
        i=i' ∧ j=j' ∧ r=r' := by
    intro i i' j j' r r' hh
    have hh' := finProdFinEquiv.injective hh
    have hi := congrArg Prod.fst hh'
    have hjr := finProdFinEquiv.injective (congrArg Prod.snd hh')
    exact ⟨hi,congrArg Prod.fst hjr,congrArg Prod.snd hjr⟩
  rcases x with ⟨i,j⟩ | (⟨i,j⟩ | i) <;>
    rcases y with ⟨i',j'⟩ | (⟨i',j'⟩ | i')
  · obtain ⟨hi,hj,_⟩ := hp _ _ _ _ _ _ he
    subst i'; subst j'; rfl
  · have hh := (hp _ _ _ _ _ _ he).2.2
    have := congrArg Fin.val hh
    omega
  · have hh := (hp _ _ _ _ _ _ he).2.2
    have := congrArg Fin.val hh
    omega
  · have hh := (hp _ _ _ _ _ _ he).2.2
    have := congrArg Fin.val hh
    omega
  · obtain ⟨hi,hj,_⟩ := hp _ _ _ _ _ _ he
    have hj' : j=j' := Fin.ext (congrArg (fun z : Fin B => z.val) hj)
    subst i'; subst j'; rfl
  · have hj := congrArg Fin.val (hp _ _ _ _ _ _ he).2.1
    have hh := j.isLt
    change j.val=B-1 at hj
    omega
  · have hh := (hp _ _ _ _ _ _ he).2.2
    have := congrArg Fin.val hh
    omega
  · have hj := congrArg Fin.val (hp _ _ _ _ _ _ he).2.1
    have hh := j'.isLt
    change B-1=j'.val at hj
    omega
  · have hi := congrArg Fin.val (hp _ _ _ _ _ _ he).1
    have hi' : i=i' := Fin.ext hi
    subst i'; rfl

def pairedEdgeMap (A B : ℕ) (hA : 0 < A) (hB : 0 < B)
    (z : PairedEdgeIndex A B) : Fin (A*(B*2)-1) :=
  ⟨(pairedEdgeStart A B hA hB z).val,by
    have := pairedEdgeStart_before_last A B hA hB z
    omega⟩

theorem pairedEdgeMap_injective (A B : ℕ) (hA : 0 < A) (hB : 0 < B) :
    Function.Injective (pairedEdgeMap A B hA hB) := by
  intro x y he
  apply pairedEdgeStart_injective A B hA hB
  apply Fin.ext
  have hh := congrArg (fun z : Fin (A*(B*2)-1) => z.val) he
  exact hh

noncomputable def pairedEdgeEquiv (A B : ℕ) (hA : 0 < A) (hB : 0 < B) :
    PairedEdgeIndex A B ≃ Fin (A*(B*2)-1) :=
  Equiv.ofBijective (pairedEdgeMap A B hA hB)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨pairedEdgeMap_injective A B hA hB,by
        simp only [PairedEdgeIndex,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
        have h₁ : A-1+1=A := by omega
        have h₂ : B-1+1=B := by omega
        have hpos : 0 < A*(B*2) := Nat.mul_pos hA (Nat.mul_pos hB (by decide))
        have hsum : A*B+(A*(B-1)+(A-1))+1=A*(B*2) := by
          calc
            A*B+(A*(B-1)+(A-1))+1=A*B+A*(B-1)+((A-1)+1) := by omega
            _=A*(B+(B-1)+1) := by rw [h₁]; ring
            _=A*(B*2) := by congr 1; omega
        omega⟩)

#print axioms pairedEdgeStart_before_last
#print axioms pairedEdgeStart_injective
#print axioms pairedEdgeEquiv
end GillibertFairTraversal
