import HaarAbelianOddProjectedDeletion
import BipartiteWalkParity
import InitialNeighbourSurvival
import HaarAbelianSideSwap
import AutomorphismGeodesicDeletion

namespace GillibertGeodesicDeletion
open SimpleGraph
attribute [local instance] Classical.propDecidable

private theorem connected_induce_delete_pair_of_equivalent_predicates
    {V : Type*} (K : SimpleGraph V) (U W : Set V)
    (hUW : ∀ z,z∈U ↔ z∈W) (x y : V)
    (hxU : x∈U) (hyU : y∈U) (hxW : x∈W) (hyW : y∈W)
    (hc : ((K.induce U).deleteEdges
      {s((⟨x,hxU⟩ : ↥U),⟨y,hyU⟩)}).Connected) :
    ((K.induce W).deleteEdges
      {s((⟨x,hxW⟩ : ↥W),⟨y,hyW⟩)}).Connected := by
  classical
  let f : ↥U → ↥W := fun z => ⟨z.val,(hUW z.val).mp z.property⟩
  let g : ↥W → ↥U := fun z => ⟨z.val,(hUW z.val).mpr z.property⟩
  have hgf (z : ↥U) : g (f z)=z := Subtype.ext rfl
  have hgx : g ⟨x,hxW⟩=(⟨x,hxU⟩ : ↥U) := Subtype.ext rfl
  have hgy : g ⟨y,hyW⟩=(⟨y,hyU⟩ : ↥U) := Subtype.ext rfl
  let F : (K.induce U).deleteEdges {s((⟨x,hxU⟩ : ↥U),⟨y,hyU⟩)} →g
      (K.induce W).deleteEdges {s((⟨x,hxW⟩ : ↥W),⟨y,hyW⟩)} :=
    { toFun := f
      map_rel' := by
        intro z w h
        obtain ⟨ha,hn⟩ := SimpleGraph.deleteEdges_adj.mp h
        apply SimpleGraph.deleteEdges_adj.mpr
        refine ⟨ha,?_⟩
        intro he
        apply hn
        have he' : s(f z,f w)=s((⟨x,hxW⟩ : ↥W),⟨y,hyW⟩) :=
          Set.mem_singleton_iff.mp he
        have hh := congrArg (Sym2.map g) he'
        simpa only [Sym2.map_mk,hgf,hgx,hgy,Set.mem_singleton_iff] using hh }
  apply hc.map F
  intro z
  exact ⟨g z,Subtype.ext rfl⟩

private theorem connected_induce_of_equivalent_predicates
    {V : Type*} (K : SimpleGraph V) (U W : Set V)
    (hUW : ∀ z,z∈U ↔ z∈W) (hc : (K.induce U).Connected) :
    (K.induce W).Connected := by
  let f : K.induce U →g K.induce W :=
    { toFun := fun z => ⟨z.val,(hUW z.val).mp z.property⟩
      map_rel' := fun h => h }
  apply hc.map f
  intro z
  exact ⟨⟨z.val,(hUW z.val).mpr z.property⟩,Subtype.ext rfl⟩

/-- The two other neighbours are extracted from the actual three-element
connection set. They are not supplied as auxiliary data. -/
theorem abelianHaarGraph_odd_cons_geodesic_complement_connected
    {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (S : Finset A) (hS : S.card=3)
    (hG : (abelianHaarGraph (S : Set A)).Connected)
    (hg : 5 ≤ (abelianHaarGraph (S : Set A)).girth)
    {b0 a0 a' : A}
    (h : (abelianHaarGraph (S : Set A)).Adj (Sum.inr b0) (Sum.inl a0))
    (q : (abelianHaarGraph (S : Set A)).Walk (Sum.inl a0) (Sum.inl a'))
    (hp : (q.cons h).length=(abelianHaarGraph (S : Set A)).dist (Sum.inr b0) (Sum.inl a')) :
    ((abelianHaarGraph (S : Set A)).induce {z | z∉(q.cons h).support}).Connected := by
  classical
  let H := abelianHaarGraph (S : Set A)
  have haS : a0-b0 ∈ S := h
  have herase : (S.erase (a0-b0)).card=2 := by
    rw [Finset.card_erase_of_mem haS,hS]
  obtain ⟨s1,s2,hs12,hpair⟩ := Finset.card_eq_two.mp herase
  have hs1e : s1 ∈ S.erase (a0-b0) := by rw [hpair]; simp
  have hs2e : s2 ∈ S.erase (a0-b0) := by rw [hpair]; simp
  have hs1 := (Finset.mem_erase.mp hs1e).2
  have hs2 := (Finset.mem_erase.mp hs2e).2
  have hs10 := (Finset.mem_erase.mp hs1e).1
  have hs20 := (Finset.mem_erase.mp hs2e).1
  let x := b0+s1
  let y := b0+s2
  have hxS : x-b0 ∈ (S : Set A) := by simpa [x] using hs1
  have hyS : y-b0 ∈ (S : Set A) := by simpa [y] using hs2
  have hxa : x≠a0 := by
    intro he
    apply hs10
    have hh := congrArg (fun z => z-b0) he
    simpa [x] using hh
  have hya : y≠a0 := by
    intro he
    apply hs20
    have hh := congrArg (fun z => z-b0) he
    simpa [y] using hh
  have hallS : ∀ s ∈ (S : Set A),s=a0-b0 ∨ s=x-b0 ∨ s=y-b0 := by
    intro s hs
    by_cases he : s=a0-b0
    · exact Or.inl he
    · have hm : s ∈ S.erase (a0-b0) := Finset.mem_erase.mpr ⟨he,hs⟩
      rw [hpair] at hm
      have hm' : s=s1 ∨ s=s2 := by simpa only [Finset.mem_insert,Finset.mem_singleton] using hm
      simpa [x,y] using Or.inr hm'
  have hxP : Sum.inl x∉(q.cons h).support :=
    initial_neighbour_other_than_cons_vertex_survives h q hp hxS
      (fun he => hxa (Sum.inl.inj he))
  have hyP : Sum.inl y∉(q.cons h).support :=
    initial_neighbour_other_than_cons_vertex_survives h q hp hyS
      (fun he => hya (Sum.inl.inj he))
  obtain ⟨k,hk⟩ := right_left_walk_has_odd_length H
    (abelianHaarGraph_no_left_edges (S : Set A))
    (abelianHaarGraph_no_right_edges (S : Set A)) (q.cons h)
  obtain ⟨r,_,hr,hsupport⟩ := odd_geodesic_cons_projects_to_left_half_square H
    (abelianHaarGraph_no_left_edges (S : Set A))
    (abelianHaarGraph_no_right_edges (S : Set A)) h q hp k hk
  have hxr : x∉r.support := fun hx => hxP ((hsupport x).mp hx)
  have hyr : y∉r.support := fun hy => hyP ((hsupport y).mp hy)
  have hc := haar_odd_projected_complement_delete_pair_connected S hS hG hg
    b0 a0 x y a' h q hp hxS hyS hxa hya hallS r hr hsupport hxr hyr
  have hUW : ∀ z,(z∉r.support) ↔ (Sum.inl z∉(q.cons h).support) := by
    intro z
    exact not_congr (hsupport z)
  have hcP := connected_induce_delete_pair_of_equivalent_predicates
    (leftBipartiteHalfSquare H) {z | z∉r.support}
    {z | Sum.inl z∉(q.cons h).support} hUW x y hxr hyr hxP hyP hc
  have hall : ∀ z,H.Adj (Sum.inl z) (Sum.inr b0) → z=a0 ∨ z=x ∨ z=y := by
    intro z hz
    rcases hallS (z-b0) hz with he | he | he
    · exact Or.inl (by have hh := congrArg (fun t => t+b0) he; simpa only [sub_add_cancel] using hh)
    · exact Or.inr (Or.inl (by have hh := congrArg (fun t => t+b0) he; simpa only [sub_add_cancel] using hh))
    · exact Or.inr (Or.inr (by have hh := congrArg (fun t => t+b0) he; simpa only [sub_add_cancel] using hh))
  exact odd_geodesic_complement_connected_of_half_square_deleted_pair H
    (abelianHaarGraph_no_right_edges (S : Set A))
    (fun b => (abelianHaarGraph_right_degree S b).trans hS) hg (q.cons h) hp
    a0 x y (by simpa only [Walk.getVert_cons_succ,Walk.getVert_zero] using
      (q.cons h).getVert_mem_support 1)
    hall hxP hyP hcP

theorem abelianHaarGraph_odd_geodesic_complement_connected
    {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (S : Finset A) (hS : S.card=3)
    (hG : (abelianHaarGraph (S : Set A)).Connected)
    (hg : 5 ≤ (abelianHaarGraph (S : Set A)).girth)
    {b a : A} (p : (abelianHaarGraph (S : Set A)).Walk (Sum.inr b) (Sum.inl a))
    (hp : p.length=(abelianHaarGraph (S : Set A)).dist (Sum.inr b) (Sum.inl a)) :
    ((abelianHaarGraph (S : Set A)).induce {z | z∉p.support}).Connected := by
  cases p with
  | @cons _ w _ h q =>
    cases w with
    | inl a0 => exact abelianHaarGraph_odd_cons_geodesic_complement_connected S hS hG hg h q hp
    | inr b0 => exact (abelianHaarGraph_no_right_edges (S : Set A) b b0 h).elim

/-- Complete geodesic deletion for the actual connected cubic abelian
Haar model without four-cycles. Every auxiliary parity, neighbour triple,
cycle and projection premise is discharged internally. -/
theorem hasGeodesicDeletion_abelianHaarGraph_of_girth_ge_five
    {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (S : Finset A) (hS : S.card=3)
    (hG : (abelianHaarGraph (S : Set A)).Connected)
    (hg : 5 ≤ (abelianHaarGraph (S : Set A)).girth) :
    HasGeodesicDeletion (abelianHaarGraph (S : Set A)) := by
  classical
  let H := abelianHaarGraph (S : Set A)
  intro u v p _ hp
  cases u with
  | inl a =>
    cases v with
    | inl a' =>
      obtain ⟨k,hk⟩ := left_left_walk_has_even_length H
        (abelianHaarGraph_no_left_edges (S : Set A))
        (abelianHaarGraph_no_right_edges (S : Set A)) p
      exact abelianHaarGraph_even_left_geodesic_complement_connected S hS hG hg p hp k hk
    | inr b =>
      have hrev : p.reverse.length=H.dist (Sum.inr b) (Sum.inl a) := by
        simpa only [Walk.length_reverse,SimpleGraph.dist_comm] using hp
      have hc := abelianHaarGraph_odd_geodesic_complement_connected S hS hG hg p.reverse hrev
      apply connected_induce_of_equivalent_predicates H
        {z | z∉p.reverse.support} {z | z∉p.support} _ hc
      intro z
      simp only [Walk.support_reverse,List.mem_reverse]
  | inr b =>
    cases v with
    | inl a => exact abelianHaarGraph_odd_geodesic_complement_connected S hS hG hg p hp
    | inr b' =>
      let φ := abelianHaarSideSwapIso (S : Set A)
      let q := p.map φ.toHom
      have hqgeo := automorphism_map_geodesic H φ p hp
      have hqtyped : q.length=H.dist (Sum.inl (-b)) (Sum.inl (-b')) := hqgeo
      obtain ⟨k,hk⟩ := left_left_walk_has_even_length H
        (abelianHaarGraph_no_left_edges (S : Set A))
        (abelianHaarGraph_no_right_edges (S : Set A)) q
      have hc := abelianHaarGraph_even_left_geodesic_complement_connected S hS hG hg q hqtyped k hk
      exact (connected_geodesic_complement_map_iff H φ p).mpr hc

#print axioms abelianHaarGraph_odd_cons_geodesic_complement_connected
#print axioms abelianHaarGraph_odd_geodesic_complement_connected
#print axioms hasGeodesicDeletion_abelianHaarGraph_of_girth_ge_five
end GillibertGeodesicDeletion
