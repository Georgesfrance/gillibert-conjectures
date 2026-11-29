import FairLexicographicInside

namespace GillibertFairTraversal.Lexicographic
open SimpleGraph PathSequences PermutationBundle
variable {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] {d e : ℕ}
variable (P : Family G d) (B : Family H e)

abbrev Choice := Fin B.r × (W → Idx P)

def low (z : Choice P B) : Σ a,Σ b,(graph G H).Walk a b :=
  ⟨_,_,follow (fun w => path P (z.2 w)) (B.path z.1)⟩

theorem low_ham (z : Choice P B) : (low P B z).2.2.IsHamiltonian := by
  apply follow_hamiltonian _ _ (B.ham z.1)
  intro w
  obtain ⟨f,i⟩ := z.2 w
  cases f
  · exact P.ham i
  · intro x
    change (P.path i).reverse.support.count x=1
    simpa using P.ham i x

def factor (W : Type) [Fintype W] := Fintype.card (Idx P)^(Fintype.card W-2)
def inner := B.r*(factor P W*(Fintype.card (Idx P)*(2*P.k)))
def outer := factor P W*(P.t*P.t)*B.k

theorem low_inner (hm : 2≤Fintype.card W) (z : W) {x y : V} (h : G.Adj x y) :
    (∑ i,(low P B i).2.2.edges.count s((x,z),(y,z)))=inner P B := by
  let : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp hm
  obtain ⟨w,hw⟩ := exists_ne z
  simp only [low,Fintype.sum_prod_type,follow_inside_total P _ (B.ham _) z w hw.symm x y h,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rfl

theorem low_outer (x y : V) {u v : W} (h : H.Adj u v) :
    (∑ i,(low P B i).2.2.edges.count s((x,u),(y,v)))=outer P B := by
  simp only [low,Fintype.sum_prod_type,follow_cross_total P _ h.ne x y,← Finset.mul_sum,B.edges s(u,v) h]
  rfl

theorem bounds (hn : 2≤Fintype.card V) : 0 < inner P B ∧ outer P B ≤ inner P B := by
  obtain ⟨_,htk⟩ := CartesianWeights.endpoint_bounds _ d _ _ hn P.degree_pos P.degree_bound P.covered P.incidence
  have card : Fintype.card (Idx P)=2*P.r := by simp [Idx]
  have hR : 0<Fintype.card (Idx P) := by rw [card]; exact Nat.mul_pos (by decide) P.positive
  have htR : P.t≤Fintype.card (Idx P) := by rw [card,P.balance]; omega
  have hBk : B.k≤2*B.r := by
    rw [B.balance]
    have hd := B.degree_pos
    have := Nat.mul_le_mul_right B.k (show 1≤e by omega)
    simp only [one_mul] at this
    omega
  have hF : 0<factor P W := Nat.pow_pos hR
  constructor
  · exact Nat.mul_pos B.positive (Nat.mul_pos hF (Nat.mul_pos hR (Nat.mul_pos (by decide) P.covered)))
  · unfold outer inner
    calc
      _ ≤ factor P W*(Fintype.card (Idx P)*P.k)*(2*B.r) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul htR htk)) hBk
      _ = _ := by ring

#print axioms low_inner
#print axioms low_outer
#print axioms bounds
end GillibertFairTraversal.Lexicographic