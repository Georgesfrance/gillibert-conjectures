import TwoValueWeightedFreeGain

namespace GillibertFairTraversal
open SimpleGraph TwoValueFreeGain

/-- The cost of the actual complete-graph walk built from a support list
is exactly the sum over its consecutive vertex pairs. -/
theorem complete_walkWeight_ofSupport
    {V : Type*} (w : Sym2 V → ℝ) :
    ∀ (l : List V) (hne : l ≠ []) (hchain : l.IsChain (⊤ : SimpleGraph V).Adj),
      walkWeight w (Walk.ofSupport l hne hchain) =
        ((l.zip l.tail).map (fun ab => w s(ab.1,ab.2))).sum := by
  intro l
  induction l with
  | nil => intro hne; exact (hne rfl).elim
  | cons a l ih =>
    intro hne hchain
    cases l with
    | nil => simp [walkWeight,Walk.ofSupport_singleton]
    | cons b l =>
      change walkWeight w (Walk.cons hchain.rel
        (Walk.ofSupport (b :: l) (l.cons_ne_nil b) hchain.of_cons)) = _
      calc
        _ = w s(a,b) + walkWeight w
            (Walk.ofSupport (b :: l) (l.cons_ne_nil b) hchain.of_cons) :=
          walkWeight_cons w hchain.rel _
        _ = w s(a,b) + (((b :: l).zip (b :: l).tail).map
            (fun ab => w s(ab.1,ab.2))).sum :=
          congrArg (fun z => w s(a,b)+z) (ih (l.cons_ne_nil b) hchain.of_cons)
        _ = _ := rfl

#print axioms complete_walkWeight_ofSupport
end GillibertFairTraversal
