import CubicArcOddGirth
import EvenThetaRigidity

namespace GillibertGeodesicDeletion
open SimpleGraph

theorem even_cycle_two_arc_decomposition {V : Type*} {G : SimpleGraph V}
    {u : V} (c : G.Walk u u) (hc : c.IsCycle) :
    ∃ (s t : V) (hus : G.Adj u s) (hut : G.Adj u t) (q : G.Walk s t),
      s ≠ t ∧ c = (q.cons hus).concat hut.symm := by
  cases c with
  | nil => exact False.elim (hc.ne_nil rfl)
  | @cons u s u hus p =>
    cases p with
    | nil =>
      have hh := hc.three_le_length
      simp at hh
    | @cons s w u hsw p =>
      obtain ⟨t,q,htu,he⟩ := Walk.exists_cons_eq_concat hsw p
      have hceq : (Walk.cons hus (Walk.cons hsw p)) = (q.cons hus).concat htu := by
        rw [Walk.concat_cons,← he]
      have hqc : ((q.cons hus).concat htu).IsCycle := hceq ▸ hc
      have htail : (q.concat htu).IsPath := by
        simpa [Walk.concat_cons] using hqc.isPath_tail
      have hqp : q.IsPath := ((Walk.concat_isPath_iff htu).mp htail).1
      refine ⟨s,t,hus,htu.symm,q,?_,?_⟩
      · intro hst
        have hn := (hqp.nil_iff_eq).mpr hst
        have hz := hn.length_eq_zero
        have hh := hqc.three_le_length
        simp [hz] at hh
      · simpa using hceq

theorem even_third_neighbour_of_degree_three {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u s t : V) (hd : G.degree u = 3) (hs : G.Adj u s) (ht : G.Adj u t) (hst : s ≠ t) :
    ∃ a, G.Adj u a ∧ a ≠ s ∧ a ≠ t ∧
      ∀ b, G.Adj u b → b=s ∨ b=t ∨ b=a := by
  classical
  have hex : ∃ a, G.Adj u a ∧ a ≠ s ∧ a ≠ t := by
    by_contra h
    push Not at h
    have hsub : G.neighborFinset u ⊆ {s,t} := by
      intro a ha
      have hadj := (G.mem_neighborFinset u a).mp ha
      by_cases he : a=s
      · simp [he]
      · simp [h a hadj he]
    have hh := Finset.card_le_card hsub
    simp only [SimpleGraph.card_neighborFinset_eq_degree,hd,Finset.card_insert_of_notMem,
      Finset.mem_singleton,hst,not_false_eq_true,Finset.card_singleton] at hh
    omega
  obtain ⟨a,ha,has,hat⟩ := hex
  have hsub : {s,t,a} ⊆ G.neighborFinset u := by
    intro b hb
    simp only [Finset.mem_insert,Finset.mem_singleton] at hb
    rcases hb with hb | hb | hb
    · rw [hb]; exact (G.mem_neighborFinset u s).mpr hs
    · rw [hb]; exact (G.mem_neighborFinset u t).mpr ht
    · rw [hb]; exact (G.mem_neighborFinset u a).mpr ha
  have hcard : ({s,t,a} : Finset V).card = 3 := by simp [hst,has.symm,hat.symm]
  have heq : ({s,t,a} : Finset V) = G.neighborFinset u :=
    Finset.eq_of_subset_of_card_le hsub (by simp [hd,hcard])
  refine ⟨a,ha,has,hat,?_⟩
  intro b hb
  have hm : b ∈ ({s,t,a} : Finset V) := by
    rw [heq]
    exact (G.mem_neighborFinset u b).mpr hb
  simpa only [Finset.mem_insert,Finset.mem_singleton] using hm


def IsNeighbourPairTransitive {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u s t v a b, G.Adj u s → G.Adj u t → s ≠ t →
    G.Adj v a → G.Adj v b → a ≠ b →
    ∃ φ : G ≃g G, φ u = v ∧
      ((φ s = a ∧ φ t = b) ∨ (φ s = b ∧ φ t = a))

theorem cubic_arc_transitive_neighbour_pair_transitive
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ u, G.degree u = 3) (hArc : IsArcTransitive G) :
    IsNeighbourPairTransitive G := by
  classical
  intro u s t v a b hus hut hst hva hvb hab
  obtain ⟨e,hue,hes,het,_⟩ :=
    even_third_neighbour_of_degree_three G u s t (hreg u) hus hut hst
  obtain ⟨f,hvf,hfa,hfb,hall⟩ :=
    even_third_neighbour_of_degree_three G v a b (hreg v) hva hvb hab
  obtain ⟨φ,hφu,hφe⟩ := hArc u e v f hue hvf
  have hφs : G.Adj v (φ s) := by
    have hh : G.Adj (φ u) (φ s) := φ.toHom.map_adj hus
    simpa only [hφu] using hh
  have hφt : G.Adj v (φ t) := by
    have hh : G.Adj (φ u) (φ t) := φ.toHom.map_adj hut
    simpa only [hφu] using hh
  have hsf : φ s ≠ f := by
    intro h
    exact hes (φ.injective (hφe.trans h.symm))
  have htf : φ t ≠ f := by
    intro h
    exact het (φ.injective (hφe.trans h.symm))
  have hne : φ s ≠ φ t := φ.injective.ne hst
  have hs := hall (φ s) hφs
  have ht := hall (φ t) hφt
  refine ⟨φ,hφu,?_⟩
  aesop

theorem even_cycle_pair_rigid_of_source
    {V : Type*} {G : SimpleGraph V} (r : ℕ)
    (hPair : IsNeighbourPairTransitive G)
    (u s t z : V) (hus : G.Adj u s) (hut : G.Adj u t) (hst : s ≠ t)
    (hsource : ∀ c : G.Walk u u, c.IsCycle → c.length = 2*r →
      ((c.getVert 1 = s ∧ c.reverse.getVert 1 = t) ∨
       (c.getVert 1 = t ∧ c.reverse.getVert 1 = s)) → c.getVert r = z) :
    EvenCyclePairRigid G r := by
  classical
  intro v c d hc hd hcl hdl hfirst hlast
  obtain ⟨a,b,hva,hvb,q,hab,hceq⟩ := even_cycle_two_arc_decomposition c hc
  have hcf : c.getVert 1 = a := by
    rw [hceq]
    simp [Walk.concat_eq_append]
  have hcp : c.getVert (c.length-1) = b := by
    change c.penultimate = b
    rw [hceq]
    exact Walk.penultimate_concat (q.cons hva) hvb.symm
  have hcr : c.reverse.getVert 1 = b := by simpa [Walk.getVert_reverse] using hcp
  have hdf : d.getVert 1 = a := hfirst.symm.trans hcf
  have hdr : d.reverse.getVert 1 = b := by
    rw [Walk.getVert_reverse]
    exact hlast.symm.trans hcp
  obtain ⟨φ,hφv,hφpair⟩ := hPair v a b u s t hva hvb hab hus hut hst
  subst u
  have hmc : (c.map φ.toHom).getVert r = z := by
    apply hsource (c.map φ.toHom) (hc.map φ.injective) (by simpa using hcl)
    simpa [Walk.getVert_map, Walk.reverse_map, hcf,hcr] using hφpair
  have hmd : (d.map φ.toHom).getVert r = z := by
    apply hsource (d.map φ.toHom) (hd.map φ.injective) (by simpa using hdl)
    simpa [Walk.getVert_map, Walk.reverse_map, hdf,hdr] using hφpair
  apply φ.injective
  simpa using hmc.trans hmd.symm

theorem minimum_cycle_through_neighbour_pair
    {V : Type*} {G : SimpleGraph V} (hPair : IsNeighbourPairTransitive G)
    (hacyc : ¬ G.IsAcyclic) (u s t : V)
    (hus : G.Adj u s) (hut : G.Adj u t) (hst : s ≠ t) :
    ∃ q : G.Walk s t, ((q.cons hus).concat hut.symm).IsCycle ∧
      ((q.cons hus).concat hut.symm).length = G.girth := by
  classical
  obtain ⟨u0,c0,hc0,hglen⟩ := G.exists_girth_eq_length.mpr hacyc
  obtain ⟨s0,t0,h0s,h0t,q0,hst0,hceq⟩ := even_cycle_two_arc_decomposition c0 hc0
  have hbase : ((q0.cons h0s).concat h0t.symm).IsCycle := hceq ▸ hc0
  have hbmin : ((q0.cons h0s).concat h0t.symm).length = G.girth := by
    rw [← hceq,← hglen]
  obtain ⟨φ,hφu,hpair⟩ := hPair u0 s0 t0 u s t h0s h0t hst0 hus hut hst
  rcases hpair with ⟨hs,ht⟩ | ⟨ht,hs⟩
  · subst u
    subst s
    subst t
    refine ⟨q0.map φ.toHom,?_,?_⟩
    · have hm : (((q0.cons h0s).concat h0t.symm).map φ.toHom).IsCycle := hbase.map φ.injective
      simpa [Walk.concat_eq_append] using hm
    · simpa only [Walk.length_concat,Walk.length_cons,Walk.length_map] using hbmin
  · subst u
    subst s
    subst t
    have hrev : ((q0.reverse.cons h0t).concat h0s.symm).IsCycle := by
      simpa [Walk.reverse_concat,Walk.reverse_cons,Walk.concat_cons,Walk.concat_eq_append] using hbase.reverse
    refine ⟨q0.reverse.map φ.toHom,?_,?_⟩
    · have hm : (((q0.reverse.cons h0t).concat h0s.symm).map φ.toHom).IsCycle := hrev.map φ.injective
      simpa [Walk.concat_eq_append] using hm
    · simpa only [Walk.length_concat,Walk.length_cons,Walk.length_map,Walk.length_reverse] using hbmin

#print axioms minimum_cycle_through_neighbour_pair
#print axioms even_cycle_pair_rigid_of_source
#print axioms cubic_arc_transitive_neighbour_pair_transitive
end GillibertGeodesicDeletion
