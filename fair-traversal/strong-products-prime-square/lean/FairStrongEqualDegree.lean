import FairStrongRectangularAssembly
import FairLexicographicProduct

namespace GillibertFairTraversal.StrongSnake
open SimpleGraph

def strongSwap (G : SimpleGraph V) (H : SimpleGraph W) : strongProd G H ≃g strongProd H G where
  toEquiv := Equiv.prodComm _ _
  map_rel_iff' := by
    rintro ⟨a,u⟩ ⟨b,v⟩
    change (H.Adj u v ∧ a=b ∨ u=v ∧ G.Adj a b ∨ H.Adj u v ∧ G.Adj a b) ↔
      (G.Adj a b ∧ u=v ∨ a=b ∧ H.Adj u v ∨ G.Adj a b ∧ H.Adj u v)
    tauto

theorem fair_strong_clique_left {V W : Type} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (clique : ∀ x,G.IsUniversal x)
    (d e : ℕ) (rg : ∀ x,G.degree x=d) (rh : ∀ y,H.degree y=e) (fg : Fair G) (fh : Fair H) :
    Fair (strongProd G H) := by
  have eq : strongProd G H = Lexicographic.graph G H := by
    ext ⟨x,u⟩ ⟨y,v⟩
    change (G.Adj x y ∧ u=v ∨ x=y ∧ H.Adj u v ∨ G.Adj x y ∧ H.Adj u v) ↔
      (u=v ∧ G.Adj x y ∨ H.Adj u v)
    by_cases same : x=y
    · subst y
      simp
    · have := clique x same
      tauto
  rw [eq]
  exact Lexicographic.fair_lexicographic_product G H d e rg rh fg fh

/-- The factors can have different orders and need not be isomorphic. -/
theorem fair_strong_equal_degree {V W : Type} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (d : ℕ) (rg : ∀ x,G.degree x=d) (rh : ∀ y,H.degree y=d)
    (fg : Fair G) (fh : Fair H) : Fair (strongProd G H) := by
  obtain ⟨v,_,_,_⟩ := fair_implies_hasHamiltonianPath G fg
  obtain ⟨w,_,_,_⟩ := fair_implies_hasHamiltonianPath H fh
  let x := Fintype.card V-1
  let y := Fintype.card W-1
  have dx : d ≤ x := Nat.le_sub_one_of_lt ((rg v) ▸ G.degree_lt_card_verts v)
  have dy : d ≤ y := Nat.le_sub_one_of_lt ((rh w) ▸ H.degree_lt_card_verts w)
  by_cases cx : d=x
  · exact fair_strong_clique_left G H (fun i => (G.degree_eq_card_sub_one i).mp ((rg i).trans cx))
      d d rg rh fg fh
  by_cases cy : d=y
  · exact fair_of_graphIso (strongSwap H G) (fair_strong_clique_left H G
      (fun i => (H.degree_eq_card_sub_one i).mp ((rh i).trans cy)) d d rh rg fh fg)
  have hx : d+1 ≤ x := by omega
  have hy : d+1 ≤ y := by omega
  have hx' : 2 ≤ Fintype.card V := by dsimp [x] at hx; omega
  have hy' : 2 ≤ Fintype.card W := by dsimp [y] at hy; omega
  apply Rectangular.fair_rectangular G H d d rg rh hx' hy' fg fh
  · change x*(d+d+d*d) ≤ (x*y+x+y)*d
    nlinarith only [Nat.mul_le_mul_left (x*d) hy,Nat.zero_le (y*d)]
  · change y*(d+d+d*d) ≤ (x*y+x+y)*d
    nlinarith only [Nat.mul_le_mul_left (y*d) hx,Nat.zero_le (x*d)]

#print axioms fair_strong_equal_degree
end GillibertFairTraversal.StrongSnake