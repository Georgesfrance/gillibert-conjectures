import FairCartesianSnakeFamily
import FairCartesianMixWeights
import FairHamiltonianEndpointCounts
import FairCartesianCoverageBridge
import FairCartesianSwap
import FairGraphIsoTransport

namespace GillibertFairTraversal.CartesianTraversal
open SimpleGraph CartesianCoverage

private theorem sum_edge_counts {V : Type} [DecidableEq V] {G : SimpleGraph V} {r : ℕ}
    {a b : Fin r → V} (p : ∀ i,G.Walk (a i) (b i)) (hp : ∀ i,(p i).IsHamiltonian)
    (e : Sym2 V) :
    (∑ i,(p i).edges.count e) = (Finset.univ.filter fun i => e ∈ (p i).edges).card := by
  simp_rw [hamiltonian_edge_count _ (hp _) _]
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter]

theorem fair_boxProd_of_regular_nontrivial
    {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (d e : ℕ) (regG : ∀ x,G.degree x=d) (regH : ∀ y,H.degree y=e)
    (hn : 2 ≤ Fintype.card V) (hm : 2 ≤ Fintype.card W) (fg : Fair G) (fh : Fair H) :
    Fair (G.boxProd H) := by
  obtain ⟨r,k,hr,hk,a,b,P,hP,cP⟩ := fg
  obtain ⟨s,l,hs,hl,c,f,Q,hQ,cQ⟩ := fh
  let : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  let : Nonempty (Fin s) := ⟨⟨0,hs⟩⟩
  obtain ⟨t,_,nP,hR,ht,endsP⟩ := exists_uniform_endpoint_count_of_fair_regular_family
    G d r k hn regG a b P hP cP
  obtain ⟨u,_,nQ,hS,hu,endsQ⟩ := exists_uniform_endpoint_count_of_fair_regular_family
    H e s l hm regH c f Q hQ cQ
  have hdn := G.degree_lt_card_verts (a ⟨0,hr⟩)
  have hem := H.degree_lt_card_verts (c ⟨0,hs⟩)
  rw [regG] at hdn
  rw [regH] at hem
  have hd : 0<d := by
    by_contra! hz
    have hp := Nat.mul_pos (Nat.mul_pos (by decide : 0<2) hr) (show 0<Fintype.card V-1 by omega)
    simp_all
  have he : 0<e := by
    by_contra! hz
    have hp := Nat.mul_pos (Nat.mul_pos (by decide : 0<2) hs) (show 0<Fintype.card W-1 by omega)
    simp_all
  obtain ⟨hA,_,hK,hBalance⟩ := CartesianWeights.cartesian_mix_weights _ _ d e r s k l t u
    hn hm hd he (by omega) (by omega) hk hl hR.symm hS.symm ht hu
  let S := snakeFamily P Q
  let T := snakeFamily Q P
  apply fair_of_two_cartesian_count_families G H
    (fun i => (S i).1) (fun i => (S i).2.1) (fun i => (T i).1.swap) (fun i => (T i).2.1.swap)
    (fun i => (S i).2.2) (fun i => swapWalk (T i).2.2)
    (snakeFamily_ham P Q hP hQ) (fun i => swapWalk_isHamiltonian (snakeFamily_ham Q P hQ hP i))
    (2*s*k) (t*l) (u*k) (2*r*l) _ _ _ hA hK
  · intro y edge h
    simp_rw [row_edge_count]
    exact snakeFamily_rows P Q y edge k hQ ((sum_edge_counts P hP edge).trans (cP edge h))
  · intro x edge h
    simp_rw [column_edge_count]
    exact snakeFamily_columns P Q x edge t l (endsP x) ((sum_edge_counts Q hQ edge).trans (cQ edge h))
  · intro y edge h
    simp_rw [row_edge_count,swapWalk_inRow_count]
    exact snakeFamily_columns Q P y edge u k (endsQ y) ((sum_edge_counts P hP edge).trans (cP edge h))
  · intro x edge h
    simp_rw [column_edge_count,swapWalk_inColumn_count]
    exact snakeFamily_rows Q P x edge l hP ((sum_edge_counts Q hQ edge).trans (cQ edge h))
  · rfl
  · exact hBalance

private def singletonRightIso {V W : Type} [Subsingleton W]
    (G : SimpleGraph V) (H : SimpleGraph W) (w : W) : G ≃g G.boxProd H where
  toFun x := (x,w)
  invFun z := z.1
  left_inv _ := rfl
  right_inv z := Prod.ext rfl (Subsingleton.elim _ _)
  map_rel_iff' := SimpleGraph.boxProd_adj_left

/-- Cartesian products preserve catalogue fairness for finite regular graphs. -/
theorem fair_boxProd_of_regular
    {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (d e : ℕ) (regG : ∀ x,G.degree x=d) (regH : ∀ y,H.degree y=e)
    (fg : Fair G) (fh : Fair H) : Fair (G.boxProd H) := by
  by_cases hn : 2 ≤ Fintype.card V
  · by_cases hm : 2 ≤ Fintype.card W
    · exact fair_boxProd_of_regular_nontrivial G H d e regG regH hn hm fg fh
    · let : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      obtain ⟨w,_,_,_⟩ := fair_implies_hasHamiltonianPath H fh
      exact fair_of_graphIso (singletonRightIso G H w) fg
  · let : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    obtain ⟨v,_,_,_⟩ := fair_implies_hasHamiltonianPath G fg
    exact fair_of_graphIso (boxProdComm H G) (fair_of_graphIso (singletonRightIso H G v) fh)

#print axioms fair_boxProd_of_regular

#print axioms fair_boxProd_of_regular_nontrivial
end GillibertFairTraversal.CartesianTraversal