import OddGirthBypass

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Arc transitivity stated directly through graph automorphisms. -/
def IsArcTransitive {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u v x y, G.Adj u v → G.Adj x y →
    ∃ φ : G ≃g G, φ u = x ∧ φ v = y

private theorem cycle_two_arc_decomposition {V : Type*} {G : SimpleGraph V}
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

private theorem third_neighbour_of_degree_three {V : Type*} [Fintype V]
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

#print axioms cycle_two_arc_decomposition
#print axioms third_neighbour_of_degree_three

/-- Every finite connected cubic arc-transitive graph of odd girth has
Geodesic Deletion, with no assumption on diameter or Cayley structure. -/
theorem hasGeodesicDeletion_of_cubic_arc_transitive_odd_girth
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hcubic : ∀ u, G.degree u = 3)
    (hArc : IsArcTransitive G) (hodd : Odd G.girth) : HasGeodesicDeletion G := by
  classical
  obtain ⟨r,hr⟩ := hodd
  have hgpos : 0 < G.girth := by omega
  have hacyc : ¬ G.IsAcyclic := by
    intro hh
    have hz := hh.girth_eq_zero
    omega
  obtain ⟨u0,c0,hc0,hglen⟩ := G.exists_girth_eq_length.mpr hacyc
  obtain ⟨s0,t0,h0s,h0t,q0,hst0,hceq⟩ := cycle_two_arc_decomposition c0 hc0
  have hbase : ((q0.cons h0s).concat h0t.symm).IsCycle := hceq ▸ hc0
  have hblen : ((q0.cons h0s).concat h0t.symm).length = 2*r+1 := by
    rw [← hceq,← hglen]
    omega
  have hbmin : ((q0.cons h0s).concat h0t.symm).length = G.girth := by rw [← hceq,← hglen]
  obtain ⟨a0,h0a,ha0s,ha0t,_⟩ :=
    third_neighbour_of_degree_three G u0 s0 t0 (hcubic u0) h0s h0t hst0
  apply hasGeodesicDeletion_of_minimum_odd_cycles_through_two_arcs G hG (by intro u; rw [hcubic u]; omega)
  intro u s t hus hut hst
  obtain ⟨a,hua,has,hat,hall⟩ :=
    third_neighbour_of_degree_three G u s t (hcubic u) hus hut hst
  obtain ⟨φ,hφu,hφa⟩ := hArc u0 a0 u a h0a hua
  have hφs : G.Adj u (φ s0) := by
    have hh : G.Adj (φ u0) (φ s0) := φ.toHom.map_adj h0s
    simpa only [hφu] using hh
  have hφt : G.Adj u (φ t0) := by
    have hh : G.Adj (φ u0) (φ t0) := φ.toHom.map_adj h0t
    simpa only [hφu] using hh
  have hφsa : φ s0 ≠ a := by
    intro he
    exact ha0s (φ.injective (hφa.trans he.symm))
  have hφta : φ t0 ≠ a := by
    intro he
    exact ha0t (φ.injective (hφa.trans he.symm))
  have hφst : φ s0 ≠ φ t0 := φ.injective.ne hst0
  have hpair : (φ s0=s ∧ φ t0=t) ∨ (φ s0=t ∧ φ t0=s) := by
    have hs := hall (φ s0) hφs
    have ht := hall (φ t0) hφt
    aesop
  rcases hpair with ⟨hs,ht⟩ | ⟨ht,hs⟩
  · subst u
    subst s
    subst t
    refine ⟨r,q0.map φ.toHom,?_,?_,?_⟩
    · have hm : (((q0.cons h0s).concat h0t.symm).map φ.toHom).IsCycle := hbase.map φ.injective
      simpa [Walk.concat_eq_append] using hm
    · simpa only [Walk.length_concat,Walk.length_cons,Walk.length_map] using hblen
    · simpa only [Walk.length_concat,Walk.length_cons,Walk.length_map] using hbmin
  · subst u
    subst s
    subst t
    have hrev : ((q0.reverse.cons h0t).concat h0s.symm).IsCycle := by
      simpa [Walk.reverse_concat,Walk.reverse_cons,Walk.concat_cons,Walk.concat_eq_append] using hbase.reverse
    refine ⟨r,q0.reverse.map φ.toHom,?_,?_,?_⟩
    · have hm : (((q0.reverse.cons h0t).concat h0s.symm).map φ.toHom).IsCycle := hrev.map φ.injective
      simpa [Walk.concat_eq_append] using hm
    · simpa only [Walk.length_concat,Walk.length_cons,Walk.length_map,Walk.length_reverse] using hblen
    · simpa only [Walk.length_concat,Walk.length_cons,Walk.length_map,Walk.length_reverse] using hbmin

#print axioms hasGeodesicDeletion_of_cubic_arc_transitive_odd_girth
end GillibertGeodesicDeletion
