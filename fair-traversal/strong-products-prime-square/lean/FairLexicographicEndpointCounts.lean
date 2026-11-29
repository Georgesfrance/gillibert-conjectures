import FairLexicographicTraversal
import FairIndependentCopyLabels

namespace GillibertFairTraversal.Lexicographic
open SimpleGraph PathSequences PermutationBundle
set_option backward.isDefEq.respectTransparency false
variable {W I : Type} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]

theorem two_site_sum (x y : W) (hne : x≠y) (g : I → I → ℕ) :
    (∑ f : W → I,g (f x) (f y)) = Fintype.card I^(Fintype.card W-2)*∑ a,∑ b,g a b := by
  classical
  have eval (f : W → I) : g (f x) (f y)=∑ a,∑ b,(if f x=a ∧ f y=b then 1 else 0)*g a b := by
    simp [ite_and,ite_mul,Finset.sum_ite_irrel]
  simp_rw [eval]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s:=Finset.univ (α:=W → I)) (t:=Finset.univ (α:=I))]
  simp only [← Finset.sum_mul,IndependentCopies.two_labels x y hne,←Finset.mul_sum]

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
variable (P : Family G d)

theorem two_endpoints (u v : W) (huv : u≠v) (x y : V) :
    (∑ f : W → Idx P, if finish P (f u)=x ∧ start P (f v)=y then 1 else 0) =
      Fintype.card (Idx P)^(Fintype.card W-2)*(P.t*P.t) := by
  rw [two_site_sum u v huv (fun i j => if finish P i=x ∧ start P j=y then 1 else 0)]
  congr 1
  have factor (i j : Idx P) : (if finish P i=x ∧ start P j=y then 1 else 0 : ℕ) =
      (if x=finish P i then 1 else 0)*(if y=start P j then 1 else 0) := by
    by_cases hx : x=finish P i <;> by_cases hy : y=start P j <;> simp_all [eq_comm]
  simp only [factor,← Finset.mul_sum,start_count,← Finset.sum_mul,finish_count]


private theorem layer_cross_zero {H : SimpleGraph W} {x' y' : V} (p : G.Walk x' y')
    (z u v : W) (ne : u≠v) (x y : V) :
    (p.map (layer G H z)).edges.count s((x,u),(y,v))=0 := by
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    simp only [Walk.map_cons,Walk.edges_cons,List.count_cons,ih,zero_add,beq_iff_eq]
    apply if_neg
    intro he
    have hproj := congrArg (Sym2.map Prod.snd) he
    change s(z,z)=s(u,v) at hproj
    rcases Sym2.eq_iff.mp hproj with ⟨hu,hv⟩ | ⟨hv,hu⟩ <;> exact ne (hu.symm.trans hv)

theorem follow_cross_total {H : SimpleGraph W} {s t : W} (q : H.Walk s t)
    {u v : W} (ne : u≠v) (x y : V) :
    (∑ f : W → Idx P, (follow (fun z => path P (f z)) q).edges.count s((x,u),(y,v))) =
    Fintype.card (Idx P)^(Fintype.card W-2)*(P.t*P.t)*q.edges.count s(u,v) := by
  induction q with
  | @nil z =>
    simp only [follow,layer_cross_zero _ _ _ _ ne,Walk.edges_nil,List.count_nil,mul_zero,Finset.sum_const_zero]
  | @cons a b c h q ih =>
    simp only [follow,Walk.edges_append,Walk.edges_cons,List.count_append,List.count_cons,
      layer_cross_zero _ _ _ _ ne,zero_add,Finset.sum_add_distrib,ih,Nat.mul_add,beq_iff_eq]
    congr 1
    change (∑ f : W → Idx P, if s((finish P (f a),a),(start P (f b),b))=s((x,u),(y,v)) then 1 else 0)=_
    by_cases same : s(a,b)=s(u,v)
    · rw [if_pos same,mul_one]
      rcases Sym2.eq_iff.mp same with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · simpa [Sym2.eq_iff,Prod.ext_iff,h.ne,h.ne.symm] using two_endpoints P a b h.ne x y
      · simpa [Sym2.eq_iff,Prod.ext_iff,h.ne,h.ne.symm] using two_endpoints P a b h.ne y x
    · rw [if_neg same,mul_zero]
      apply Finset.sum_eq_zero
      intro f _
      apply if_neg
      exact fun he => same (congrArg (Sym2.map Prod.snd) he)

#print axioms follow_cross_total
#print axioms two_site_sum
#print axioms two_endpoints
end GillibertFairTraversal.Lexicographic