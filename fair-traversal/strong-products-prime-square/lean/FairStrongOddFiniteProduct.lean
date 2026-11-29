import FairStrongOddProducts
import FairStrongProductStructure
import FairCompleteCatalogue

namespace GillibertFairTraversal.StrongSnake.FiniteProduct
open SimpleGraph Finset

def graph {n : ℕ} {V : Fin n → Type} (G : ∀ i,SimpleGraph (V i)) : SimpleGraph (∀ i,V i) where
  Adj x y := x ≠ y ∧ ∀ i,x i=y i ∨ (G i).Adj (x i) (y i)
  symm := ⟨fun _ _ h=> ⟨h.1.symm,fun i=>(h.2 i).elim (fun e=>Or.inl e.symm) (fun a=>Or.inr a.symm)⟩⟩
  loopless := ⟨fun _ h=>h.1 rfl⟩

instance {n : ℕ} {V : Fin n → Type} [∀ i,DecidableEq (V i)] (G : ∀ i,SimpleGraph (V i))
    [∀ i,DecidableRel (G i).Adj] : DecidableRel (graph G).Adj :=
  fun x y=>inferInstanceAs (Decidable (x ≠ y ∧ ∀ i,x i=y i ∨ (G i).Adj (x i) (y i)))

private theorem closed {n : ℕ} {V : Fin n → Type} (G : ∀ i,SimpleGraph (V i)) (x y : ∀ i,V i) :
    x=y ∨ (graph G).Adj x y ↔ ∀ i,x i=y i ∨ (G i).Adj (x i) (y i) := by
  constructor
  · rintro (rfl|h)
    · exact fun _=>Or.inl rfl
    · exact h.2
  · intro h; by_cases e : x=y
    · exact Or.inl e
    · exact Or.inr ⟨e,h⟩

def splitIso {n : ℕ} {V : Fin (n+1) → Type} (G : ∀ i,SimpleGraph (V i)) :
    graph G ≃g strongProd (G 0) (graph (fun i=>G i.succ)) where
  toFun x := (x 0,fun i=>x i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv x := by funext i; refine Fin.cases ?_ (fun j=>?_) i <;> rfl
  right_inv p := by cases p; rfl
  map_rel_iff' := by
    intro x y
    let u := fun i : Fin n=>x i.succ
    let v := fun i : Fin n=>y i.succ
    change ((G 0).Adj (x 0) (y 0) ∧ u=v ∨ x 0=y 0 ∧ (graph _).Adj u v ∨
      (G 0).Adj (x 0) (y 0) ∧ (graph _).Adj u v) ↔ (graph G).Adj x y
    have eq : x=y ↔ x 0=y 0 ∧ u=v := by
      constructor
      · rintro rfl; exact ⟨rfl,rfl⟩
      · rintro ⟨h,k⟩; funext i; exact Fin.cases h (fun j=>congrFun k j) i
    have ne₁ : (G 0).Adj (x 0) (y 0) → x 0≠y 0 := Adj.ne
    have ne₂ : (graph (fun i=>G i.succ)).Adj u v → u≠v := Adj.ne
    have coord : (∀ i,x i=y i ∨ (G i).Adj (x i) (y i)) ↔
        (x 0=y 0 ∨ (G 0).Adj (x 0) (y 0)) ∧ (u=v ∨ (graph (fun i=>G i.succ)).Adj u v) := by
      rw [closed]
      exact ⟨fun h=>⟨h 0,fun i=>h i.succ⟩,fun h i=>Fin.cases h.1 h.2 i⟩
    change _ ↔ x≠y ∧ _
    rw [ne_eq,eq,coord]
    tauto

theorem degree_closed {n : ℕ} {V : Fin n → Type} [∀ i,Fintype (V i)] [∀ i,DecidableEq (V i)]
    (G : ∀ i,SimpleGraph (V i)) [∀ i,DecidableRel (G i).Adj] (x : ∀ i,V i) :
    (graph G).degree x+1=∏ i,((G i).degree (x i)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ,←(splitIso G).degree_eq x]
    change (strongProd (G 0) (graph (fun i=>G i.succ))).degree (x 0,fun i=>x i.succ)+1=_
    rw [degree_succ,ih]

theorem fair_odd {n : ℕ} {V : Fin n → Type} [∀ i,Fintype (V i)] [∀ i,DecidableEq (V i)]
    (G : ∀ i,SimpleGraph (V i)) [∀ i,DecidableRel (G i).Adj]
    (d : Fin n → ℕ) (reg : ∀ i x,(G i).degree x=d i)
    (odd : ∀ i,Odd (Fintype.card (V i))) (fair : ∀ i,Fair (G i)) : Fair (graph G) := by
  induction n with
  | zero =>
    have h : graph G=⊤ := Subsingleton.elim _ _
    rw [h]; exact fair_complete
  | succ n ih =>
    let H := graph (fun i : Fin n=>G i.succ)
    let z := ∏ i : Fin n,(d i.succ+1)
    have pos : 0<z := Finset.prod_pos (fun i _=>Nat.succ_pos _)
    have regH (x) : H.degree x=z-1 := by
      have h := degree_closed (fun i : Fin n=>G i.succ) x
      simp only [reg] at h
      change H.degree x+1=z at h
      omega
    have od : Odd (Fintype.card (∀ i : Fin n,V i.succ)) := by
      rw [Fintype.card_pi]
      exact Finset.prod_induction _ _ (fun a b ha hb=>ha.mul hb) (by decide) (fun i _=>odd i.succ)
    apply fair_of_graphIso (splitIso G).symm
    exact Rectangular.fair_of_odd_orders (G 0) H (d 0) (z-1) (reg 0) regH (odd 0) od (fair 0)
      (ih (fun i=>G i.succ) (fun i=>d i.succ) (fun i=>reg i.succ) (fun i=>odd i.succ) (fun i=>fair i.succ))

#print axioms degree_closed
#print axioms fair_odd
end GillibertFairTraversal.StrongSnake.FiniteProduct
