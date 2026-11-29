import FairLexicographicProfiles

namespace GillibertFairTraversal.Lexicographic
open SimpleGraph PathSequences PermutationBundle
set_option backward.isDefEq.respectTransparency false
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

private noncomputable def relabel (H : SimpleGraph W) :
    IndependentCopies.graph H (Fin (Fintype.card V)) ≃g IndependentCopies.graph H V where
  toEquiv := (Fintype.equivFin V).symm.prodCongr (Equiv.refl W)
  map_rel_iff' := Iff.rfl

theorem fair_nontrivial (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (d e : ℕ) (reg : ∀ x,G.degree x=d)
    (reg' : ∀ y,H.degree y=e) (hn : 2≤Fintype.card V) (hm : 2≤Fintype.card W)
    (fg : Fair G) (fh : Fair H) : Fair (graph G H) := by
  obtain ⟨P⟩ := family_exists G d reg hn fg
  obtain ⟨B⟩ := family_exists H e reg' hm fh
  let : Nonempty (Fin B.r) := ⟨⟨0,B.positive⟩⟩
  let : Nonempty (Fin P.r) := ⟨⟨0,P.positive⟩⟩
  have independent : Fair (IndependentCopies.graph H V) :=
    fair_of_graphIso (relabel H) (IndependentCopies.fair_independent_blowup H e reg' hm fh _ (by omega))
  obtain ⟨r,c,_,hc,a,b,Q,ham,cov⟩ := independent
  have inc : IndependentCopies.graph H V ≤ graph G H := fun _ _ h => Or.inr h
  let S (j : Fin r) : Σ a,Σ b,(graph G H).Walk a b := ⟨a j,b j,(Q j).mapLe inc⟩
  have hS (j : Fin r) : (S j).2.2.IsHamiltonian := by
    simpa only [S,Walk.IsHamiltonian,Walk.support_mapLe_eq_support] using ham j
  obtain ⟨pos,le⟩ := bounds P B hn
  apply fair_of_two_weighted_counts _ (low P B) S (low_ham P B) hS
    c (inner P B - outer P B) (c*inner P B) hc (Nat.mul_pos hc pos)
  intro edge has
  induction edge using Sym2.ind with
  | _ z t =>
    obtain ⟨x,u⟩ := z
    obtain ⟨y,v⟩ := t
    have adj : (u=v ∧ G.Adj x y) ∨ H.Adj u v := has
    simp only [S,Walk.edges_mapLe_eq_edges]
    rcases adj with ⟨rfl,hxy⟩|huv
    · rw [low_inner P B hm u hxy]
      have absent (j : Fin r) : (Q j).edges.count s((x,u),(y,u))=0 := by
        apply List.count_eq_zero.mpr
        intro h
        exact (show H.Adj u u from (Q j).adj_of_mem_edges h).ne rfl
      simp [absent]
    · rw [low_outer P B x y huv]
      have count : (∑ j,(Q j).edges.count s((x,u),(y,v)))=c := by
        rw [←cov s((x,u),(y,v)) (show H.Adj u v from huv),Finset.card_eq_sum_ones,Finset.sum_filter]
        simp_rw [CartesianCoverage.hamiltonian_edge_count _ (ham _) _]
      rw [count,Nat.mul_comm (inner P B - outer P B) c,← Nat.mul_add]
      exact congrArg (c*·) (by omega)

private def singleFiber (G : SimpleGraph V) (H : SimpleGraph W) [Subsingleton V] (x : V) :
    H ≃g graph G H where
  toFun w := (x,w)
  invFun := Prod.snd
  left_inv _ := rfl
  right_inv _ := Prod.ext (Subsingleton.elim _ _) rfl
  map_rel_iff' := by intro u v; change (u=v ∧ G.Adj x x ∨ H.Adj u v) ↔ _; simp

private def singleBase (G : SimpleGraph V) (H : SimpleGraph W) [Subsingleton W] (y : W) :
    G ≃g graph G H where
  toFun x := (x,y)
  invFun := Prod.fst
  left_inv _ := rfl
  right_inv _ := Prod.ext rfl (Subsingleton.elim _ _)
  map_rel_iff' := by intro x v; change (y=y ∧ G.Adj x v ∨ H.Adj y y) ↔ _; simp

theorem fair_lexicographic_product (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (d e : ℕ) (reg : ∀ x,G.degree x=d)
    (reg' : ∀ y,H.degree y=e) (fg : Fair G) (fh : Fair H) : Fair (graph G H) := by
  by_cases hn : 2≤Fintype.card V
  · by_cases hm : 2≤Fintype.card W
    · exact fair_nontrivial G H d e reg reg' hn hm fg fh
    · let : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      obtain ⟨y,_,_,_⟩ := fair_implies_hasHamiltonianPath H fh
      exact fair_of_graphIso (singleBase G H y) fg
  · let : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    obtain ⟨x,_,_,_⟩ := fair_implies_hasHamiltonianPath G fg
    exact fair_of_graphIso (singleFiber G H x) fh

#print axioms fair_lexicographic_product
end GillibertFairTraversal.Lexicographic