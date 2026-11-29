import FairIndependentCopyPaths

namespace GillibertFairTraversal.IndependentCopies
open SimpleGraph
variable {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

theorem two_labels (x y : V) (hne : x≠y) (a b : C) :
    (∑ f : V → C, if f x=a ∧ f y=b then 1 else 0) = Fintype.card C^(Fintype.card V-2) := by
  classical
  let S (v : V) : Finset C := if v=x then {a} else if v=y then {b} else Finset.univ
  have eq : (Finset.univ.filter fun f : V → C => f x=a ∧ f y=b) = Fintype.piFinset S := by
    ext f
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Fintype.mem_piFinset]
    constructor
    · rintro ⟨ha,hb⟩ v
      by_cases hx : v=x <;> by_cases hy : v=y <;> simp_all [S]
    · intro h
      exact ⟨by simpa [S] using h x, by simpa [S,hne.symm] using h y⟩
  rw [←Finset.card_filter,eq,Fintype.card_piFinset]
  let U := (Finset.univ : Finset V).erase x
  have hy : y ∈ U := Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ _⟩
  rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ x)]
  change (∏ v ∈ U,(S v).card)*(S x).card=_
  rw [←Finset.prod_erase_mul _ _ hy]
  have rem : ∀ v ∈ U.erase y,(S v).card=Fintype.card C := by
    intro v hv
    obtain ⟨ny,hv⟩ := Finset.mem_erase.mp hv
    have nx := (Finset.mem_erase.mp hv).1
    simp [S,nx,ny]
  rw [Finset.prod_congr rfl rem, Finset.prod_const,Finset.card_erase_of_mem hy]
  simp [S,hne.symm,U,Finset.card_erase_of_mem, Nat.sub_sub]

variable {G : SimpleGraph V} [AddCommGroup C]

def shift (f : V → C) : graph G C ≃g graph G C where
  toFun z := (z.1+f z.2,z.2)
  invFun z := (z.1-f z.2,z.2)
  left_inv z := by cases z; simp
  right_inv z := by cases z; simp
  map_rel_iff' := Iff.rfl

private theorem one_edge (u v : C × V) (x y : V) (hne : x≠y) (a b : C) :
    (∑ f : V → C, if s((shift (G:=G) f) u,(shift (G:=G) f) v)=s((a,x),(b,y)) then 1 else 0) =
    (if s(u.2,v.2)=s(x,y) then Fintype.card C^(Fintype.card V-2) else 0) := by
  obtain ⟨c,z⟩ := u
  obtain ⟨d,w⟩ := v
  change (∑ f : V → C,if s((c+f z,z),(d+f w,w))=s((a,x),(b,y)) then 1 else 0)=
    if s(z,w)=s(x,y) then _ else _
  by_cases he : s(z,w)=s(x,y)
  · rw [if_pos he]
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · convert two_labels z w hne (a-c) (b-d) using 1
      apply Finset.sum_congr rfl
      intro f _
      simp [Prod.ext_iff,hne,hne.symm,eq_sub_iff_add_eq,add_comm]
    · convert two_labels w z hne (a-d) (b-c) using 1
      apply Finset.sum_congr rfl
      intro f _
      simp [Prod.ext_iff,hne,hne.symm,eq_sub_iff_add_eq,add_comm,and_comm]
  · rw [if_neg he]
    apply Finset.sum_eq_zero
    intro f _
    apply if_neg
    intro h
    exact he (congrArg (Sym2.map Prod.snd) h)

theorem actual_edge_total {u v : C × V} (q : (graph G C).Walk u v)
    {x y : V} (hne : x≠y) (a b : C) :
    (∑ f : V → C,(q.map (shift f).toHom).edges.count s((a,x),(b,y))) =
      Fintype.card C^(Fintype.card V-2)*(q.map (forget G C)).edges.count s(x,y) := by
  induction q with
  | nil => simp
  | @cons u v w h q ih =>
    simp only [Walk.map_cons, Walk.edges_cons,List.count_cons,Finset.sum_add_distrib,ih,Nat.mul_add]
    apply congrArg (fun k : ℕ => Fintype.card C^(Fintype.card V-2)*(q.map (forget G C)).edges.count s(x,y)+k)
    simp only [beq_iff_eq,mul_ite,Nat.mul_one,Nat.mul_zero]
    exact one_edge (G:=G) u v x y hne a b

#print axioms actual_edge_total
end GillibertFairTraversal.IndependentCopies