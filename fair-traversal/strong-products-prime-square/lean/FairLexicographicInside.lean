import FairLexicographicEndpointCounts

namespace GillibertFairTraversal.Lexicographic
open SimpleGraph PathSequences PermutationBundle
set_option backward.isDefEq.respectTransparency false
variable {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {H : SimpleGraph W}

private theorem insideLayer {u v : V} (q : G.Walk u v) (w z : W) (x y : V) :
    (q.map (layer G H w)).edges.count s((x,z),(y,z)) =
      if w=z then q.edges.count s(x,y) else 0 := by
  induction q with
  | nil => simp
  | @cons u v t h q ih =>
    simp only [Walk.map_cons,Walk.edges_cons,List.count_cons,ih,beq_iff_eq]
    change _+(if s((u,w),(v,w))=s((x,z),(y,z)) then 1 else 0)=_
    by_cases hw : w=z <;> simp [hw,Sym2.eq_iff,Prod.ext_iff]

theorem follow_inside {a b : W → V} (P : ∀ w,G.Walk (a w) (b w)) {u v : W} (q : H.Walk u v)
    (z : W) (x y : V) : (follow P q).edges.count s((x,z),(y,z)) =
      (P z).edges.count s(x,y)*q.support.count z := by
  induction q with
  | @nil w =>
    simp only [follow,insideLayer,Walk.support_nil]
    by_cases hw : w=z
    · subst z; simp
    · simp [hw]
  | @cons u w v h q ih =>
    simp only [follow,Walk.edges_append,Walk.edges_cons,List.count_cons,List.count_append,
      insideLayer,ih,Walk.support_cons,beq_iff_eq]
    have notCross : s(((layer G H u) (b u)),(a w,w))≠s((x,z),(y,z)) := by
      intro he
      have hp := congrArg (Sym2.map Prod.snd) he
      change s(u,w)=s(z,z) at hp
      rcases Sym2.eq_iff.mp hp with ⟨hu,hw⟩|⟨hu,hw⟩ <;> exact h.ne (hu.trans hw.symm)
    rw [if_neg notCross]
    by_cases hz : u=z
    · subst z; simp [Nat.mul_add,Nat.add_comm]
    · simp [hz]

variable {d : ℕ} (P : Family G d)

theorem oriented_edges (edge : Sym2 V) (he : edge ∈ G.edgeSet) :
    (∑ i : Idx P,(path P i).edges.count edge)=2*P.k := by
  have hf (i : Fin P.r) : (path P (false,i)).edges=(P.path i).edges := rfl
  have ht (i : Fin P.r) : (path P (true,i)).edges=(P.path i).edges.reverse := (P.path i).edges_reverse
  change (∑ z : Bool × Fin P.r,(path P z).edges.count edge)=_
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [hf,ht,List.count_reverse,P.edges edge he,two_mul]

theorem follow_inside_total {u v : W} (q : H.Walk u v) (hq : q.IsHamiltonian)
    (z w : W) (hne : z≠w) (x y : V) (hxy : G.Adj x y) :
    (∑ f : W → Idx P, (follow (fun z => path P (f z)) q).edges.count s((x,z),(y,z))) =
    Fintype.card (Idx P)^(Fintype.card W-2)*(Fintype.card (Idx P)*(2*P.k)) := by
  simp only [follow_inside,hq z,mul_one]
  rw [two_site_sum z w hne (fun (i _ : Idx P) => (path P i).edges.count s(x,y))]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Finset.mul_sum,oriented_edges P s(x,y) hxy]
  <;> rfl

#print axioms follow_inside_total
end GillibertFairTraversal.Lexicographic