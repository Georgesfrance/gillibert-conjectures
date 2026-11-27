import MixedCycleOrbitSupply
import MixedCycleContact
import MixedPairDartOrbit
import SelectedMixedBoundary
import EquivariantOddOrientation

namespace GillibertGeodesicDeletion
open SimpleGraph

private theorem cycle_selected_neighborSet_pair
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} {v x : V}
    (c : G.Walk v v) (hc : c.IsCycle) (hx : x ∈ c.support) :
    ∃ a b, a ≠ b ∧ c.toSubgraph.spanningCoe.neighborSet x={a,b} := by
  let d := c.rotate x hx
  have hd : d.IsCycle := by simpa [d] using hc
  refine ⟨d.snd,d.penultimate,hd.snd_ne_penultimate,?_⟩
  change c.toSubgraph.neighborSet x={d.snd,d.penultimate}
  simpa [d,Walk.toSubgraph_rotate] using hd.neighborSet_toSubgraph_endpoint

private theorem cycle_matching_edge_seed
    {V : Type*} {G : SimpleGraph V} (M : SimpleGraph V) {v : V}
    (c : G.Walk v v) (hmixed : WalkUsesMatching M c) :
    ∃ x m, M.Adj x m ∧ c.toSubgraph.spanningCoe.Adj x m := by
  obtain ⟨e,he,hM⟩ := hmixed
  obtain ⟨⟨x,m⟩,rfl⟩ := Sym2.mk_surjective e
  exact ⟨x,m,hM,Walk.adj_toSubgraph_iff_mem_edges.mpr he⟩

private theorem selected_matching_edge_has_other_factor_neighbour
    {V : Type*} (G F M H : SimpleGraph V)
    (hHG : H ≤ G) (hdecomp : G=F⊔M)
    (hunique : ∀ x y z, M.Adj x y → M.Adj x z → y=z)
    (x m : V) (hM : M.Adj x m) (hH : H.Adj x m)
    (hpair : ∃ a b, a ≠ b ∧ H.neighborSet x={a,b}) :
    ∃ f, m ≠ f ∧ H.Adj x f ∧ F.Adj x f := by
  obtain ⟨a,b,hab,hN⟩ := hpair
  have hm : m=a ∨ m=b := by
    have hh : m ∈ H.neighborSet x := hH
    simpa only [hN,Set.mem_insert_iff,Set.mem_singleton_iff] using hh
  have finish (f : V) (hmf : m ≠ f) (hHf : H.Adj x f) :
      ∃ f, m ≠ f ∧ H.Adj x f ∧ F.Adj x f := by
    refine ⟨f,hmf,hHf,?_⟩
    have hg := hHG hHf
    rw [hdecomp] at hg
    exact hg.elim id (fun h => False.elim (hmf (hunique x f m h hM).symm))
  rcases hm with hm | hm
  · exact finish b (by simpa only [hm] using hab) (by
      change b ∈ H.neighborSet x; rw [hN]; simp)
  · exact finish a (by simpa only [hm] using hab.symm) (by
      change a ∈ H.neighborSet x; rw [hN]; simp)

/-- A cycle using M supplies a same-length cycle through every MF pair
whose F dart belongs to the complete source orbit. -/
theorem cycle_using_matching_supplies_complete_source_pair
    {V : Type*} [Fintype V] [DecidableEq V]
    (G F M : SimpleGraph V) [DecidableRel M.Adj]
    (hdecomp : G=F⊔M) (hMdeg : ∀ x, M.degree x=1)
    (hMinv : ∀ (φ : G ≃g G) x y, M.Adj (φ x) (φ y) ↔ M.Adj x y)
    (hdis : ∀ x y, M.Adj x y → ¬ F.Adj x y)
    (u s t : V) (hus : G.Adj u s) (hut : G.Adj u t)
    (hMs : M.Adj u s) (hFt : F.Adj u t)
    (hcomplete : ∀ x y, F.Adj x y → NeighbourInAutomorphismOrbit G u t x y)
    {v : V} (c : G.Walk v v) (hc : c.IsCycle) (hmixed : WalkUsesMatching M c) :
    ∃ q : G.Walk s t, ((q.cons hus).concat hut.symm).IsCycle ∧
      ((q.cons hus).concat hut.symm).length=c.length := by
  classical
  let H := c.toSubgraph.spanningCoe
  have hHG : H ≤ G := Subgraph.spanningCoe_le _
  have hunique : ∀ x y z, M.Adj x y → M.Adj x z → y=z := by
    intro x y z hxy hxz
    obtain ⟨m,_,hm⟩ := degree_eq_one_iff_existsUnique_adj.mp (hMdeg x)
    exact (hm y hxy).trans (hm z hxz).symm
  obtain ⟨x,m,hM,hH⟩ := cycle_matching_edge_seed M c hmixed
  have hx : x ∈ c.support := c.mem_verts_toSubgraph.mp (c.toSubgraph.edge_vert hH)
  obtain ⟨f,hmf,hHf,hF⟩ := selected_matching_edge_has_other_factor_neighbour G F M H
    hHG hdecomp hunique x m hM hH (cycle_selected_neighborSet_pair c hc hx)
  have horb := (mixed_pair_orbit_iff_cycle_dart_orbit G F M hMinv hdis hunique
    u s t x m f hMs hFt hM).mpr (hcomplete x f hF)
  exact cycle_through_pair_of_cycle_orbit_witness u s t hus hut c hc c.length rfl x m f hH hHf hmf horb

/-- In the oriented source-orbit case, finite incidence balance on the
selected cycle supplies the source MF pair somewhere on that cycle. -/
theorem cycle_using_matching_supplies_oriented_source_pair
    {V : Type*} [Fintype V] [DecidableEq V]
    (G F M : SimpleGraph V) [DecidableRel M.Adj]
    (hdecomp : G=F⊔M) (hMdeg : ∀ x, M.degree x=1)
    (hMinv : ∀ (φ : G ≃g G) x y, M.Adj (φ x) (φ y) ↔ M.Adj x y)
    (hdis : ∀ x y, M.Adj x y → ¬ F.Adj x y)
    (σ : Equiv.Perm V) (horient : ∀ x y, F.Adj x y ↔ y=σ x ∨ y=σ.symm x)
    (hne : ∀ x, σ x ≠ σ.symm x)
    (u s t : V) (hus : G.Adj u s) (hut : G.Adj u t)
    (hMs : M.Adj u s) (hFt : F.Adj u t)
    (horbit : ∀ x y, NeighbourInAutomorphismOrbit G u t x y ↔ y=σ x)
    {v : V} (c : G.Walk v v) (hc : c.IsCycle) (hmixed : WalkUsesMatching M c) :
    ∃ q : G.Walk s t, ((q.cons hus).concat hut.symm).IsCycle ∧
      ((q.cons hus).concat hut.symm).length=c.length := by
  classical
  let H := c.toSubgraph.spanningCoe
  have hHG : H ≤ G := Subgraph.spanningCoe_le _
  have hdec : ∀ x y, G.Adj x y → F.Adj x y ∨ M.Adj x y := by
    intro x y hxy; rw [hdecomp] at hxy; exact hxy
  have hunique : ∀ x y z, M.Adj x y → M.Adj x z → y=z := by
    intro x y z hxy hxz
    obtain ⟨m,_,hm⟩ := degree_eq_one_iff_existsUnique_adj.mp (hMdeg x)
    exact (hm y hxy).trans (hm z hxz).symm
  obtain ⟨x,m,hM,hH⟩ := cycle_matching_edge_seed M c hmixed
  have hx : x ∈ c.support := c.mem_verts_toSubgraph.mp (c.toSubgraph.edge_vert hH)
  have hpair : ∃ a b, a ≠ b ∧ H.neighborSet x={a,b} := cycle_selected_neighborSet_pair c hc hx
  obtain ⟨⟨y,_,hout,hin⟩,_⟩ := selected_matching_vertex_supplies_both_internal_types
    G F M H σ ∅ hHG hdec hdis horient hunique hne (by simp) x m hM hH hpair
  have hy : y ∈ c.support := c.mem_verts_toSubgraph.mp (c.toSubgraph.edge_vert hout)
  have hypair : ∃ a b, a ≠ b ∧ H.neighborSet y={a,b} := cycle_selected_neighborSet_pair c hc hy
  obtain ⟨n,hHn,hnne,horb⟩ := outgoing_boundary_supplies_source_pair_orbit
    G F M H σ hHG hdec horient hMinv hdis hunique u s t hMs hFt horbit y hout hin hypair
  exact cycle_through_pair_of_cycle_orbit_witness u s t hus hut c hc c.length rfl
    y n (σ y) hHn hout hnne horb

#print axioms cycle_using_matching_supplies_complete_source_pair
#print axioms cycle_using_matching_supplies_oriented_source_pair
/-- Both source-orbit alternatives are derived automatically from vertex
transitivity and one odd cycle in the invariant2factor. -/
theorem invariant_odd_factor_cycle_supplies_source_pair
    {V : Type*} [Fintype V] [DecidableEq V]
    (G F M : SimpleGraph V) [DecidableRel F.Adj] [DecidableRel M.Adj]
    (hdecomp : G=F⊔M) (hFdeg : ∀ x, F.degree x=2) (hMdeg : ∀ x, M.degree x=1)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x=y)
    (hFinv : ∀ (φ : G ≃g G) x y, F.Adj (φ x) (φ y) ↔ F.Adj x y)
    (hMinv : ∀ (φ : G ≃g G) x y, M.Adj (φ x) (φ y) ↔ M.Adj x y)
    (hdis : ∀ x y, M.Adj x y → ¬ F.Adj x y)
    {w : V} (d : F.Walk w w) (hd : d.IsCycle) (hodd : Odd d.length)
    (u s t : V) (hus : G.Adj u s) (hut : G.Adj u t)
    (hMs : M.Adj u s) (hFt : F.Adj u t)
    {v : V} (c : G.Walk v v) (hc : c.IsCycle) (hmixed : WalkUsesMatching M c) :
    ∃ q : G.Walk s t, ((q.cons hus).concat hut.symm).IsCycle ∧
      ((q.cons hus).concat hut.symm).length=c.length := by
  classical
  rcases neighbour_orbit_complete_or_equivariant_selection G F hVT hFdeg hFinv
      u t hFt with hcomplete | ⟨succ,hsucc,horbit,hequiv,hbij⟩
  · exact cycle_using_matching_supplies_complete_source_pair G F M hdecomp hMdeg
      hMinv hdis u s t hus hut hMs hFt hcomplete c hc hmixed
  · obtain ⟨hmutual,hedge⟩ := equivariant_odd_neighbour_selection_orients_edges
      G F hVT hFdeg succ hsucc hequiv hbij d hd hodd
    let σ : Equiv.Perm V := Equiv.ofBijective succ hbij
    have hpred (x y : V) : x=succ y ↔ y=σ.symm x := by
      constructor
      · intro he
        apply σ.injective
        change succ y = σ (σ.symm x)
        simpa only [σ.apply_symm_apply] using he.symm
      · intro he
        change x = σ y
        rw [he,σ.apply_symm_apply]
    have horient : ∀ x y, F.Adj x y ↔ y=σ x ∨ y=σ.symm x := by
      intro x y
      change F.Adj x y ↔ y=succ x ∨ y=σ.symm x
      exact (hedge x y).trans (or_congr Iff.rfl (hpred x y))
    have hne : ∀ x, σ x ≠ σ.symm x := by
      intro x he
      apply hmutual x
      change σ (σ x)=x
      have hh := congrArg σ he
      simpa only [σ.apply_symm_apply] using hh
    exact cycle_using_matching_supplies_oriented_source_pair G F M hdecomp hMdeg hMinv hdis
      σ horient hne u s t hus hut hMs hFt horbit c hc hmixed

#print axioms invariant_odd_factor_cycle_supplies_source_pair
end GillibertGeodesicDeletion
