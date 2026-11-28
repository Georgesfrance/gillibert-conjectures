import GraphWalkWeight
import DeletedPortResidualMean
import Mathlib.Logic.Equiv.Option

/-! Locally certified transport of actual complete-graph walks and row weights by equivalences. -/

namespace GillibertFairTraversal.CompleteWeightReindexing

open SimpleGraph TwoValueFreeGain IntrinsicTwoValueGain

def pullbackWeight {X Y : Type*} (f : X → Y) (w : Sym2 Y → ℝ) : Sym2 X → ℝ :=
  fun e => w (e.map f)

def completeEquivIso {X Y : Type*} (e : X ≃ Y) :
    (⊤ : SimpleGraph X) ≃g (⊤ : SimpleGraph Y) where
  toEquiv := e
  map_rel_iff' := by
    intro a b
    change e a ≠ e b ↔ a ≠ b
    exact e.injective.ne_iff

theorem walkWeight_map_equiv {X Y : Type*} (e : X ≃ Y) (w : Sym2 Y → ℝ)
    {a b : X} (p : (⊤ : SimpleGraph X).Walk a b) :
    walkWeight w (p.map (completeEquivIso e).toHom) =
      walkWeight (pullbackWeight e w) p := by
  exact graphWalkWeight_map w (completeEquivIso e).toHom p

theorem rowWeight_pullback {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (e : X ≃ Y) (w : Sym2 Y → ℝ) (x : X) :
    rowWeight (pullbackWeight e w) x = rowWeight w (e x) := by
  have hX := DeletedPortResidualMean.rowWeight_add_diag (pullbackWeight e w) x
  have hY := DeletedPortResidualMean.rowWeight_add_diag w (e x)
  have hs : (∑ y : X, w s(e x,e y)) = ∑ y : Y, w s(e x,y) := by
    apply Fintype.sum_equiv e
    intro y
    rfl
  simp only [pullbackWeight, Sym2.map_mk] at hX
  rw [hs] at hX
  linarith

theorem walkWeight_copy {X : Type*} (w : Sym2 X → ℝ) {a b a' b' : X}
    (p : (⊤ : SimpleGraph X).Walk a b) (ha : a = a') (hb : b = b') :
    walkWeight w (p.copy ha hb) = walkWeight w p := by
  cases ha
  cases hb
  rfl

theorem hamiltonian_copy {X : Type*} [DecidableEq X] {a b a' b' : X}
    (p : (⊤ : SimpleGraph X).Walk a b) (hp : p.IsHamiltonian)
    (ha : a = a') (hb : b = b') : (p.copy ha hb).IsHamiltonian := by
  cases ha
  cases hb
  exact hp

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev AfterTwo (r t : V) (hrt : r ≠ t) :=
  {x : {v : V // v ≠ r} // x ≠ (⟨t, hrt.symm⟩ : {v : V // v ≠ r})}

def twoMarkedEquiv (r t : V) (hrt : r ≠ t) : Option (Option (AfterTwo r t hrt)) ≃ V :=
  (Equiv.optionCongr (Equiv.optionSubtypeNe
    (⟨t, hrt.symm⟩ : {v : V // v ≠ r}))).trans (Equiv.optionSubtypeNe r)

omit [Fintype V] in
theorem twoMarkedEquiv_none (r t : V) (hrt : r ≠ t) :
    twoMarkedEquiv r t hrt none = r := by simp [twoMarkedEquiv]

omit [Fintype V] in
theorem twoMarkedEquiv_some_none (r t : V) (hrt : r ≠ t) :
    twoMarkedEquiv r t hrt (some none) = t := by simp [twoMarkedEquiv]

end GillibertFairTraversal.CompleteWeightReindexing

#print axioms GillibertFairTraversal.CompleteWeightReindexing.rowWeight_pullback
#print axioms GillibertFairTraversal.CompleteWeightReindexing.walkWeight_map_equiv
