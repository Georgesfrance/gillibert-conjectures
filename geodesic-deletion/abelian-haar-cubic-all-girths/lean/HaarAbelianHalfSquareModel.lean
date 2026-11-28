import BipartiteHalfSquareBasics
import GirthFiveGeodesicNeighbours
import Mathlib.Combinatorics.SimpleGraph.Cayley

namespace GillibertGeodesicDeletion
open SimpleGraph
attribute [local instance] Classical.propDecidable

/-- The actual abelian Haar graph. A left vertex a and right vertex b
are joined exactly when a-b belongs to the connection set. -/
def abelianHaarGraph {A : Type*} [AddCommGroup A] (S : Set A) :
    SimpleGraph (A ⊕ A) where
  Adj x y := match x,y with
    | .inl a,.inr b => a-b ∈ S
    | .inr b,.inl a => a-b ∈ S
    | _,_ => False
  symm := ⟨by intro x y; cases x  <;> cases y  <;> simp_all⟩
  loopless := ⟨by intro x; cases x  <;> simp⟩

/-- Nonzero ordered differences of the actual Haar connection set. -/
def haarDifferenceSet {A : Type*} [AddCommGroup A] (S : Set A) : Set A :=
  {d | d ≠ 0 ∧ ∃ s ∈ S, ∃ t ∈ S, d=s-t}

@[simp] theorem abelianHaarGraph_adj_left_right
    {A : Type*} [AddCommGroup A] (S : Set A) (a b : A) :
    (abelianHaarGraph S).Adj (Sum.inl a) (Sum.inr b) ↔ a-b ∈ S := Iff.rfl

@[simp] theorem abelianHaarGraph_no_left_edges
    {A : Type*} [AddCommGroup A] (S : Set A) (a b : A) :
    ¬ (abelianHaarGraph S).Adj (Sum.inl a) (Sum.inl b) := by
  exact not_false

@[simp] theorem abelianHaarGraph_no_right_edges
    {A : Type*} [AddCommGroup A] (S : Set A) (a b : A) :
    ¬ (abelianHaarGraph S).Adj (Sum.inr a) (Sum.inr b) := by
  exact not_false

theorem haarDifferenceSet_neg_mem
    {A : Type*} [AddCommGroup A] (S : Set A) {d : A}
    (hd : d ∈ haarDifferenceSet S) : -d ∈ haarDifferenceSet S := by
  obtain ⟨hd0,s,hs,t,ht,hdt⟩ := hd
  refine ⟨neg_ne_zero.mpr hd0,t,ht,s,hs,?_⟩
  rw [hdt]
  abel

/-- The half-square adjacency is derived from Haar edges, rather than
postulated as a Cayley-graph presentation. -/
theorem haar_left_half_square_adj_iff
    {A : Type*} [AddCommGroup A] (S : Set A) (a a' : A) :
    (leftBipartiteHalfSquare (abelianHaarGraph S)).Adj a a' ↔
      a ≠ a' ∧ a'-a ∈ haarDifferenceSet S := by
  constructor
  · rintro ⟨hne,b,hab,ha'b⟩
    refine ⟨hne,sub_ne_zero.mpr hne.symm,a'-b,ha'b,a-b,hab,?_⟩
    abel
  · rintro ⟨hne,_,s,hs,t,ht,he⟩
    refine ⟨hne,a-t,?_,?_⟩
    · change a-(a-t) ∈ S
      simpa only [sub_sub_cancel] using ht
    · change a'-(a-t) ∈ S
      have hval : a'-(a-t)=s := by
        calc
          a'-(a-t)=(a'-a)+t := by abel
          _=(s-t)+t := by rw [he]
          _=s := sub_add_cancel _ _
      rw [hval]
      exact hs

theorem haar_left_half_square_eq_addCayley
    {A : Type*} [AddCommGroup A] (S : Set A) :
    leftBipartiteHalfSquare (abelianHaarGraph S)=
      SimpleGraph.addCayley (haarDifferenceSet S) := by
  ext a b
  rw [haar_left_half_square_adj_iff,SimpleGraph.addCayley_adj']
  constructor
  · rintro ⟨hne,hd⟩
    exact ⟨hne,b-a,hd,Or.inl (by abel)⟩
  · rintro ⟨hne,d,hd,he | he⟩
    · refine ⟨hne,?_⟩
      have h : b-a=d := by rw [← he]; abel
      rw [h]
      exact hd
    · refine ⟨hne,?_⟩
      have h : b-a= -d := by rw [he]; abel
      rw [h]
      exact haarDifferenceSet_neg_mem S hd

/-- Absence of four-cycles forces uniqueness of every nonzero ordered
difference. The two actual length-two Haar paths are compared using girth. -/
theorem haar_nonzero_difference_representation_unique
    {A : Type*} [AddCommGroup A] (S : Set A)
    (hg : 5  ≤  (abelianHaarGraph S).girth)
    {s t s' t' : A} (hs : s ∈ S) (ht : t ∈ S)
    (hs' : s' ∈ S) (ht' : t' ∈ S)
    (hst : s ≠ t) (he : t-s=t'-s') : s=s' ∧ t=t' := by
  classical
  let G := abelianHaarGraph S
  have hd : t-s ≠ 0 := sub_ne_zero.mpr hst.symm
  have h0s : G.Adj (Sum.inl 0) (Sum.inr (-s)) := by
    change 0-(-s) ∈ S
    simpa using hs
  have hds : G.Adj (Sum.inr (-s)) (Sum.inl (t-s)) := by
    change (t-s)-(-s) ∈ S
    simpa using ht
  have h0s' : G.Adj (Sum.inl 0) (Sum.inr (-s')) := by
    change 0-(-s') ∈ S
    simpa using hs'
  have hds' : G.Adj (Sum.inr (-s')) (Sum.inl (t-s)) := by
    change (t-s)-(-s') ∈ S
    rw [he]
    simpa using ht'
  let p : G.Walk (Sum.inl 0) (Sum.inl (t-s)) := hds.toWalk.cons h0s
  let q : G.Walk (Sum.inl 0) (Sum.inl (t-s)) := hds'.toWalk.cons h0s'
  have hp : p.IsPath := by
    simp [p,Walk.cons_isPath_iff,Ne.symm hd]
  have hq : q.IsPath := by
    simp [q,Walk.cons_isPath_iff,Ne.symm hd]
  have hpq : p=q := paths_eq_of_sum_length_lt_girth hp hq (by
    simp only [p,q,Walk.length_cons,Walk.length_nil]
    change 4 < (abelianHaarGraph S).girth
    omega)
  have hsEq : s=s' := by
    have hh := congrArg (fun w => w.getVert 1) hpq
    change Sum.inr (-s)=Sum.inr (-s') at hh
    exact neg_injective (Sum.inr.inj hh)
  refine ⟨hsEq,?_⟩
  rw [hsEq] at he
  have hh := congrArg (fun z => z+s') he
  simpa only [sub_add_cancel] using hh

private def haarSide {A : Type*} : A ⊕ A → Bool
  | .inl _ => false
  | .inr _ => true

private theorem haar_walk_length_parity
    {A : Type*} [AddCommGroup A] (S : Set A)
    {u v : A ⊕ A} (p : (abelianHaarGraph S).Walk u v) :
    p.length%2=if haarSide u=haarSide v then 0 else 1 := by
  induction p with
  | nil => simp [haarSide]
  | @cons u w v h p ih =>
    simp only [Walk.length_cons]
    cases u <;> cases w <;> cases v <;>
      simp_all [abelianHaarGraph,haarSide] <;> omega

theorem haar_left_half_square_connected
    {A : Type*} [AddCommGroup A] (S : Set A)
    (hG : (abelianHaarGraph S).Connected) :
    (leftBipartiteHalfSquare (abelianHaarGraph S)).Connected := by
  classical
  have hA : Nonempty A := by
    obtain ⟨x⟩ := hG.nonempty
    cases x with
    | inl a => exact ⟨a⟩
    | inr a => exact ⟨a⟩
  have := hA
  refine ⟨?_⟩
  intro a b
  obtain ⟨p,hp⟩ := hG.exists_walk_length_eq_dist (Sum.inl a) (Sum.inl b)
  have heven : p.length%2=0 := by
    simpa only [haarSide,ite_true] using haar_walk_length_parity S p
  obtain ⟨q,_,_,_⟩ := even_geodesic_projects_to_left_half_square
    (abelianHaarGraph S) (abelianHaarGraph_no_left_edges S)
    (abelianHaarGraph_no_right_edges S) p hp (p.length/2) (by omega)
  exact q.reachable

/-- Cardinal six is derived from the six distinct ordered differences of
the three-element connection set; no Sidon assumption is added. -/
theorem haar_left_half_square_degree_six
    {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (S : Finset A) (hS : S.card=3)
    (hg : 5  ≤  (abelianHaarGraph (S : Set A)).girth) (a : A) :
    (leftBipartiteHalfSquare (abelianHaarGraph (S : Set A))).degree a=6 := by
  classical
  let G := leftBipartiteHalfSquare (abelianHaarGraph (S : Set A))
  let f : ↥S.offDiag → G.neighborSet a := fun st => ⟨a+(st.val.1-st.val.2),by
    obtain ⟨hs,ht,hne⟩ := Finset.mem_offDiag.mp st.property
    change (leftBipartiteHalfSquare (abelianHaarGraph (S : Set A))).Adj a _
    rw [haar_left_half_square_adj_iff]
    have hd : st.val.1-st.val.2 ≠ 0 := sub_ne_zero.mpr hne
    refine ⟨?_,?_,st.val.1,hs,st.val.2,ht,?_⟩
    · intro he
      have hz : st.val.1-st.val.2=0 := by
        have hh : a+(st.val.1-st.val.2)=a+0 := by simpa using he.symm
        exact add_left_cancel hh
      exact hd hz
    · simpa using hd
    · abel⟩
  have hfinj : Function.Injective f := by
    intro st uv he
    have hd : st.val.1-st.val.2=uv.val.1-uv.val.2 :=
      add_left_cancel (congrArg Subtype.val he)
    obtain ⟨hs,ht,hne⟩ := Finset.mem_offDiag.mp st.property
    obtain ⟨hu,hv,hune⟩ := Finset.mem_offDiag.mp uv.property
    have hh := haar_nonzero_difference_representation_unique (S : Set A) hg
      ht hs hv hu hne.symm hd
    exact Subtype.ext (Prod.ext hh.2 hh.1)
  have hfsurj : Function.Surjective f := by
    intro b
    have hb := (haar_left_half_square_adj_iff (S : Set A) a b.val).mp b.property
    obtain ⟨s,hs,t,ht,he⟩ := hb.2.2
    have hne : s ≠ t := by
      intro h
      exact hb.2.1 (by simpa [h] using he)
    refine ⟨⟨(s,t),Finset.mem_offDiag.mpr ⟨hs,ht,hne⟩⟩,?_⟩
    apply Subtype.ext
    change a+(s-t)=b.val
    calc
      a+(s-t)=a+(b.val-a) := by rw [he]
      _=b.val := by abel
  let E := Equiv.ofBijective f ⟨hfinj,hfsurj⟩
  have hc : Fintype.card ↥S.offDiag=6 := by
    simp only [Fintype.card_coe,Finset.offDiag_card,hS]
  have heq := Fintype.card_congr E
  rw [G.card_neighborSet_eq_degree] at heq
  exact heq.symm.trans hc

#print axioms haar_left_half_square_adj_iff
#print axioms haar_left_half_square_eq_addCayley
#print axioms haar_nonzero_difference_representation_unique
#print axioms haar_left_half_square_connected
#print axioms haar_left_half_square_degree_six
end GillibertGeodesicDeletion
