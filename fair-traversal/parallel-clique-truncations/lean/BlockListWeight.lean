import ResidualPermutationWalk
import GraphWalkWeight

/-! SOURCE ONLY until checked. Exact internal and boundary cost accounting
for concatenated support blocks in the LOW/HIGH global constructions. -/

namespace GillibertFairTraversal.BlockListWeight
open ResidualPermutationWalk

def seamWeight {V : Type*} (f : V → V → ℝ) (l r : List V) : ℝ :=
  match l.getLast?, r.head? with
  | some a, some b => f a b
  | _, _ => 0

def boundaryWeight {V : Type*} (f : V → V → ℝ) : List (List V) → ℝ
  | [] => 0
  | [_] => 0
  | l :: r :: blocks => seamWeight f l r + boundaryWeight f (r :: blocks)

theorem listCost_append {V : Type*} (f : V → V → ℝ) (l r : List V) :
    listCost f (l ++ r) = listCost f l + listCost f r + seamWeight f l r := by
  induction l with
  | nil => simp [listCost, seamWeight]
  | cons a l ih =>
    cases l with
    | nil =>
      cases r with
      | nil => simp [listCost, seamWeight]
      | cons b r => simp [listCost, seamWeight, add_comm]
    | cons b l =>
      simp only [List.cons_append, listCost]
      simp only [List.cons_append] at ih
      rw [ih]
      simp only [seamWeight, List.getLast?_cons_cons]
      ring

theorem listCost_flatten {V : Type*} (f : V → V → ℝ) :
    ∀ (blocks : List (List V)), [] ∉ blocks →
      listCost f blocks.flatten =
        (blocks.map (listCost f)).sum + boundaryWeight f blocks := by
  intro blocks
  induction blocks with
  | nil => intro _; simp [listCost, boundaryWeight]
  | cons l blocks ih =>
    intro hnone
    cases blocks with
    | nil => simp [boundaryWeight]
    | cons r blocks =>
      have hr : r ≠ [] := by
        intro he
        apply hnone
        simp [he]
      have ht : [] ∉ r :: blocks := by
        intro he
        exact hnone (List.mem_cons_of_mem l he)
      have hs : seamWeight f l (r :: blocks).flatten = seamWeight f l r := by
        simp only [List.flatten_cons, seamWeight, List.head?_append_of_ne_nil _ hr]
      rw [List.flatten_cons, listCost_append, ih ht, hs]
      simp only [List.map_cons, List.sum_cons, boundaryWeight]
      ring

#print axioms listCost_append
#print axioms listCost_flatten
end GillibertFairTraversal.BlockListWeight
