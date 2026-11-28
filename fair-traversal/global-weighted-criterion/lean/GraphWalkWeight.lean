import CompleteWalkWeightOfSupport

/-! SOURCE ONLY until checked. Weighted walks in the actual ambient graph,
rather than only in a complete local port graph. -/

namespace GillibertFairTraversal
open SimpleGraph TwoValueFreeGain

def graphWalkWeight {V : Type*} {G : SimpleGraph V} (w : Sym2 V → ℝ)
    {a b : V} (p : G.Walk a b) : ℝ := (p.edges.map w).sum

theorem graphWalkWeight_cons {V : Type*} {G : SimpleGraph V}
    (w : Sym2 V → ℝ) {a b c : V} (hab : G.Adj a b) (p : G.Walk b c) :
    graphWalkWeight w (Walk.cons hab p) = w s(a,b) + graphWalkWeight w p := by
  simp only [graphWalkWeight, Walk.edges_cons, List.map_cons, List.sum_cons]

theorem graphWalkWeight_append {V : Type*} {G : SimpleGraph V}
    (w : Sym2 V → ℝ) {a b c : V} (p : G.Walk a b) (q : G.Walk b c) :
    graphWalkWeight w (p.append q) = graphWalkWeight w p + graphWalkWeight w q := by
  simp only [graphWalkWeight, Walk.edges_append, List.map_append, List.sum_append]

theorem graphWalkWeight_map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (w : Sym2 W → ℝ) (φ : G →g H) {a b : V} (p : G.Walk a b) :
    graphWalkWeight w (p.map φ) = graphWalkWeight (fun e => w (e.map φ)) p := by
  induction p with
  | nil => simp [graphWalkWeight]
  | cons hab p ih =>
    simp only [Walk.map_cons, graphWalkWeight_cons, Sym2.map_mk, ih]

theorem graphWalkWeight_ofSupport {V : Type*} {G : SimpleGraph V}
    (w : Sym2 V → ℝ) :
    ∀ (l : List V) (hne : l ≠ []) (hc : l.IsChain G.Adj),
      graphWalkWeight w (Walk.ofSupport l hne hc) =
        ((l.zip l.tail).map (fun ab => w s(ab.1,ab.2))).sum := by
  intro l
  induction l with
  | nil => intro hne; exact (hne rfl).elim
  | cons a l ih =>
    intro hne hc
    cases l with
    | nil => simp [graphWalkWeight, Walk.ofSupport_singleton]
    | cons b l =>
      change graphWalkWeight w (Walk.cons hc.rel
        (Walk.ofSupport (b :: l) (l.cons_ne_nil b) hc.of_cons)) = _
      calc
        _ = w s(a,b) + graphWalkWeight w
            (Walk.ofSupport (b :: l) (l.cons_ne_nil b) hc.of_cons) :=
          graphWalkWeight_cons w hc.rel _
        _ = w s(a,b) + (((b :: l).zip (b :: l).tail).map
            (fun ab => w s(ab.1,ab.2))).sum :=
          congrArg (fun z => w s(a,b)+z) (ih (l.cons_ne_nil b) hc.of_cons)
        _ = _ := rfl

theorem graphWalkWeight_top_eq {V : Type*} (w : Sym2 V → ℝ)
    {a b : V} (p : (⊤ : SimpleGraph V).Walk a b) :
    graphWalkWeight w p = walkWeight w p := rfl

#print axioms graphWalkWeight_append
#print axioms graphWalkWeight_map
#print axioms graphWalkWeight_ofSupport
end GillibertFairTraversal
