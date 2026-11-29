import FairStrongOddPermutedPairs
import FairStrongOddShearCounts
namespace GillibertFairTraversal.StrongSnake.Rectangular
open SimpleGraph Finset

theorem odd_pair {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel H.Adj] (e : ℕ) (regH : ∀ u,H.degree u=e)
    (odd : Odd (Fintype.card V)) {a b : V} {c f : W} (p : G.Walk a b) (q : H.Walk c f)
    (hp : p.IsHamiltonian) (hq : q.IsHamiltonian) : Nonempty (OddPair G H e p q) := by
  classical
  have card : Fintype.card V = p.length+1 := by
    have eq := Fintype.card_of_bijective (pathHom_bijective p hp)
    simpa only [Fintype.card_fin] using eq.symm
  have od : Odd (p.length+1) := card ▸ odd
  obtain ⟨σ,move,each⟩ := indexed_permutations H e regH
  choose start finish w ham supp using (fun (i : Fin e) (r : Bool) =>
    OddShear.hamiltonian p q hp hq od (σ i) (move i) r)
  apply assemble_odd_pair p q σ each (fun x => decide ((OddShear.rank p hp x).val%2=0)) start finish w ham
  · intro i u x y h; exact OddShear.rows p q hp hq od (σ i) (move i) (w i) (ham i) (supp i) x y u h
  · intro i x u v h; exact OddShear.cols p q hp hq od (σ i) (move i) (w i) (ham i) (supp i) x u v h
  · intro i x y u v h h'; simpa only [decide_eq_true_eq] using
      OddShear.diag p q hp hq od (σ i) (move i) (w i) (ham i) (supp i) x y u v h h'

theorem fair_odd_first {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (d e : ℕ) (regG : ∀ x,G.degree x=d) (regH : ∀ y,H.degree y=e)
    (hn : 2 ≤ Fintype.card V) (hm : 2 ≤ Fintype.card W) (odd : Odd (Fintype.card V))
    (fg : Fair G) (fh : Fair H) :
    let x:=Fintype.card V-1
    let y:=Fintype.card W-1
    y*(d+e+d*e)≤(x*y+x+y)*e → Fair (strongProd G H) :=
  fair_of_odd_pair_profiles G H d e regG regH hn hm fg fh (odd_pair G H e regH odd)

def strongSwap {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : strongProd G H ≃g strongProd H G where
  toEquiv := Equiv.prodComm V W
  map_rel_iff' := by
    intro p q
    change (H.Adj p.2 q.2 ∧ p.1=q.1) ∨ (p.2=q.2 ∧ G.Adj p.1 q.1) ∨ (H.Adj p.2 q.2 ∧ G.Adj p.1 q.1) ↔ _
    change _ ↔ (G.Adj p.1 q.1 ∧ p.2=q.2) ∨ (p.1=q.1 ∧ H.Adj p.2 q.2) ∨ (G.Adj p.1 q.1 ∧ H.Adj p.2 q.2)
    tauto

def singletonRight {V W : Type} [Subsingleton W]
    (G : SimpleGraph V) (H : SimpleGraph W) (w : W) : G ≃g strongProd G H where
  toFun x := (x,w)
  invFun := Prod.fst
  left_inv _ := rfl
  right_inv z := Prod.ext rfl (Subsingleton.elim _ _)
  map_rel_iff' := by intro x y; change (G.Adj x y ∧ w=w) ∨ (x=y ∧ H.Adj w w) ∨ (G.Adj x y ∧ H.Adj w w) ↔ G.Adj x y; simp

theorem fair_of_odd_orders {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (d e : ℕ) (regG : ∀ x,G.degree x=d) (regH : ∀ y,H.degree y=e)
    (oddG : Odd (Fintype.card V)) (oddH : Odd (Fintype.card W))
    (fg : Fair G) (fh : Fair H) : Fair (strongProd G H) := by
  obtain ⟨v,_,_,_⟩ := fair_implies_hasHamiltonianPath G fg
  obtain ⟨w,_,_,_⟩ := fair_implies_hasHamiltonianPath H fh
  by_cases hn : 2≤Fintype.card V
  · by_cases hm : 2≤Fintype.card W
    · have dlt := G.degree_lt_card_verts v
      have elt := H.degree_lt_card_verts w
      rw [regG] at dlt; rw [regH] at elt
      rcases at_least_one_budget (Fintype.card V-1) (Fintype.card W-1) d e (by omega) (by omega) with h|h
      · exact fair_odd_first G H d e regG regH hn hm oddG fg fh h
      · apply fair_of_graphIso (strongSwap H G)
        apply fair_odd_first H G e d regH regG hm hn oddH fh fg
        simpa only [Nat.add_comm,Nat.add_left_comm,Nat.mul_comm] using h
    · let : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact fair_of_graphIso (singletonRight G H w) fg
  · let : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact fair_of_graphIso (strongSwap H G) (fair_of_graphIso (singletonRight H G v) fh)

#print axioms fair_odd_first
#print axioms fair_of_odd_orders
end GillibertFairTraversal.StrongSnake.Rectangular