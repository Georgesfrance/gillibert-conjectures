import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup

namespace GillibertFairTraversal.SnakeLayers
variable {A B : Type*}

/-- Traverse successive rows in alternating orientations. -/
def snake : List A → List B → List (A × B)
  | [], _ => []
  | a :: as, l => l.map (Prod.mk a) ++ snake as l.reverse

theorem mem_snake (as : List A) (bs : List B) (a : A) (b : B) :
    (a,b) ∈ snake as bs ↔ a ∈ as ∧ b ∈ bs := by
  induction as generalizing bs with
  | nil => simp [snake]
  | cons x xs ih =>
    simp [snake,ih, List.mem_map, Prod.mk.injEq]
    grind

theorem nodup_snake {as : List A} (ha : as.Nodup) {bs : List B} (hb : bs.Nodup) :
    (snake as bs).Nodup := by
  induction as generalizing bs with
  | nil => simp [snake]
  | cons a as ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp ha
    apply List.nodup_append.mpr
    refine ⟨hb.map (fun x y h => (Prod.mk.inj h).2), ih tail (by simpa using hb), ?_⟩
    intro x hx y hy eq
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx
    subst y
    exact fresh ((mem_snake _ _ _ _).mp hy).1

private theorem head_row (a : A) (as : List A) (bs : List B) :
    (snake (a::as) bs).head? = bs.head?.map (Prod.mk a) := by
  cases bs with
  | nil =>
    have empty (xs : List A) : snake xs ([] : List B) = [] := by
      induction xs <;> simp [snake, *]
    simp [empty]
  | cons b bs => simp [snake]

/-- Adjacent cells either move within a row or cross to the next row at the same column. -/
def step (R : A → A → Prop) (S : B → B → Prop) (x y : A × B) : Prop :=
  (x.1 = y.1 ∧ S x.2 y.2) ∨ (R x.1 y.1 ∧ x.2 = y.2)

theorem chain_snake {R : A → A → Prop} {S : B → B → Prop}
    (symm : ∀ {x y}, S x y → S y x) {as : List A} (ha : as.IsChain R)
    {bs : List B} (hb : bs.IsChain S) : (snake as bs).IsChain (step R S) := by
  induction as generalizing bs with
  | nil => simp [snake]
  | cons a as ih =>
    apply List.isChain_append.mpr
    refine ⟨List.isChain_map_of_isChain (S := step R S) (Prod.mk a) (fun _ _ h => Or.inl ⟨rfl,h⟩) hb,
      ih ha.tail (List.isChain_reverse.mpr (hb.imp (fun _ _ h => symm h))), ?_⟩
    cases as with
    | nil => simp [snake]
    | cons a' as =>
      rw [head_row,List.head?_reverse,List.getLast?_map]
      have h := (List.isChain_cons_cons.mp ha).1
      cases bs.getLast? <;> simp [step,h]

/-- Each row occupies exactly one contiguous block of the original row length. -/
theorem row_sequence (as : List A) (bs : List B) :
    (snake as bs).map Prod.fst = as.flatMap (fun a => List.replicate bs.length a) := by
  induction as generalizing bs with
  | nil => simp [snake]
  | cons a as ih =>
    simp [snake, List.map_map, Function.comp_def, ih]

#print axioms row_sequence
#print axioms mem_snake
#print axioms nodup_snake
#print axioms chain_snake
end GillibertFairTraversal.SnakeLayers
