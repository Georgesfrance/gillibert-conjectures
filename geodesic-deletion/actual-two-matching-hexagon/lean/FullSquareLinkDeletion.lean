import EvenNonFullLinkBypass
namespace GillibertGeodesicDeletion
open SimpleGraph

private theorem square_pair_common_neighbour
    {V : Type*} {G : SimpleGraph V} {s u w:V}
    (hg:G.girth=4) (hsu:G.Adj s u) (hsw:G.Adj s w)
    (hp:MinimumCyclePair G s u w) :
    ∃x,G.Adj u x ∧ G.Adj w x ∧ x≠s := by
  classical
  obtain ⟨q,hc,hlen⟩ := minimumCyclePair_supplies_path G s u w hsu hsw hp
  have hq:q.length=2 := by simp only [Walk.length_concat,Walk.length_cons] at hlen; omega
  cases q with
  | nil => simp at hq
  | @cons u x w hux q =>
    cases q with
    | nil => simp at hq
    | @cons x y w hxy q =>
      cases q with
      | nil =>
        refine ⟨x,hux,hxy.symm,?_⟩
        intro he
        let C := (((Walk.nil.cons hxy).cons hux).cons hsu).concat hsw.symm
        have hC : C.IsCycle := hc
        have heq : C.getVert 2=C.getVert 0 := he
        have hinj := hC.getVert_injOn' (by change 2≤C.length-1; simp [C])
          (by change 0≤C.length-1; omega) heq
        omega
      | cons h q => simp only [Walk.length_cons] at hq; omega

private theorem cubic_neighbour_enumeration
    {V : Type*} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) [DecidableRel G.Adj] {u a b c:V}
    (hdeg:G.degree u=3) (ha:G.Adj u a) (hb:G.Adj u b) (hc:G.Adj u c)
    (hab:a≠b) (hca:c≠a) (hcb:c≠b) :
    ∀z,G.Adj u z→z=a∨z=b∨z=c := by
  obtain ⟨d,hud,hda,hdb,hall⟩ := even_third_neighbour_of_degree_three G u a b hdeg ha hb hab
  have hdc:d=c := by
    rcases hall c hc with he|he|he
    · exact False.elim (hca he)
    · exact False.elim (hcb he)
    · exact he.symm
  intro z hz
  simpa only [hdc] using hall z hz

private theorem square_link_no_triangle
    {V : Type*} (G:SimpleGraph V) (hg:G.girth=4) {u a b:V}
    (hua:G.Adj u a) (hub:G.Adj u b) (_hab:a≠b) : ¬G.Adj a b := by
  intro h
  have hp:(h.toWalk.cons hua).IsPath := by
    rw [Walk.cons_isPath_iff]
    exact ⟨h.isPath_toWalk,by simp [hua.ne,hub.ne]⟩
  have he := paths_eq_of_sum_length_lt_girth hp hub.isPath_toWalk
    (by simp only [Walk.length_cons,Walk.length_nil]; omega)
  have hh := congrArg Walk.length he
  simp at hh
private theorem cubic_twins_full_square_bypass
    {V : Type*} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) [DecidableRel G.Adj] (hg:G.girth=4)
    (hreg:∀v,G.degree v=3)
    (hall:∀v a b,G.Adj v a→G.Adj v b→a≠b→MinimumCyclePair G v a b)
    {u x a s t:V} (hux:u≠x) (hst:s≠t) (has:a≠s) (hat:a≠t)
    (hua:G.Adj u a) (hus:G.Adj u s) (hut:G.Adj u t)
    (hxa:G.Adj x a) (hxs:G.Adj x s) (hxt:G.Adj x t) :
    ∃w,G.Adj s w ∧ G.Adj t w ∧ w≠u ∧ w≠a ∧ w≠x := by
  obtain ⟨r,har,hru,hrx,hNa⟩ := even_third_neighbour_of_degree_three G a u x
    (hreg a) hua.symm hxa.symm hux
  obtain ⟨w,hsw,hwu,hwx,hNs⟩ := even_third_neighbour_of_degree_three G s u x
    (hreg s) hus.symm hxs.symm hux
  obtain ⟨z,htz,hzu,hzx,hNt⟩ := even_third_neighbour_of_degree_three G t u x
    (hreg t) hut.symm hxt.symm hux
  have hNu := cubic_neighbour_enumeration G (hreg u) hua hus hut has hat.symm hst.symm
  have hwrz:w=r∨w=z := by
    obtain ⟨k,huk,hwk,hks⟩ := square_pair_common_neighbour hg hus.symm hsw
      (hall s u w hus.symm hsw hwu.symm)
    rcases hNu k huk with he|he|he
    · rcases hNa w (he ▸ hwk).symm with hh|hh|hh
      · exact False.elim (hwu hh)
      · exact False.elim (hwx hh)
      · exact Or.inl hh
    · exact False.elim (hks he)
    · rcases hNt w (he ▸ hwk).symm with hh|hh|hh
      · exact False.elim (hwu hh)
      · exact False.elim (hwx hh)
      · exact Or.inr hh
  have hzrw:z=r∨z=w := by
    obtain ⟨k,huk,hzk,hkt⟩ := square_pair_common_neighbour hg hut.symm htz
      (hall t u z hut.symm htz hzu.symm)
    rcases hNu k huk with he|he|he
    · rcases hNa z (he ▸ hzk).symm with hh|hh|hh
      · exact False.elim (hzu hh)
      · exact False.elim (hzx hh)
      · exact Or.inl hh
    · rcases hNs z (he ▸ hzk).symm with hh|hh|hh
      · exact False.elim (hzu hh)
      · exact False.elim (hzx hh)
      · exact Or.inr hh
    · exact False.elim (hkt he)
  have hwz:w=z := by
    rcases hwrz with hwr|hwz
    · rcases hzrw with hzr|hzw
      · exact hwr.trans hzr.symm
      · exact hzw.symm
    · exact hwz
  have hwa:w≠a := by
    intro he
    exact square_link_no_triangle G hg hua hus has (he ▸ hsw).symm
  exact ⟨w,hsw,hwz.symm ▸ htz,hwu,hwa,hwx⟩
/-- Full square links supply the local geodesic bypass in every cubic
ordinary-girth-four graph, without any symmetry assumption. -/
theorem full_square_link_geodesic_bypass
    {V : Type*} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) [DecidableRel G.Adj] (hg:G.girth=4)
    (hreg:∀v,G.degree v=3)
    (hall:∀v a b,G.Adj v a→G.Adj v b→a≠b→MinimumCyclePair G v a b)
    {u v s t:V} (p:G.Walk u v) (hp:p.length=G.dist u v)
    (hus:G.Adj u s) (hut:G.Adj u t) (hst:s≠t)
    (hsout:s∉p.support) (htout:t∉p.support) :
    (G.induce {z|z∉p.support}).Reachable ⟨s,hsout⟩ ⟨t,htout⟩ := by
  classical
  by_contra hno
  obtain ⟨q,hc,hmin⟩ := minimumCyclePair_supplies_path G u s t hus hut (hall u s t hus hut hst)
  have hlen:((q.cons hus).concat hut.symm).length=2*2 := hmin.trans hg
  obtain ⟨hrp,hanti,havoid⟩ := minimum_even_cycle_antipode_of_no_bypass p hp hus hut
    hsout htout hno q hc 2 hlen hmin
  have hql:q.length=2 := by simp only [Walk.length_concat,Walk.length_cons] at hlen; omega
  cases q with
  | nil => simp at hql
  | @cons s x t hsx q =>
    cases q with
    | nil => simp at hql
    | @cons x y t hxy q =>
      cases q with
      | nil =>
        change x=p.getVert 2 at hanti
        have hua:G.Adj u (p.getVert 1) := by
          simpa only [Walk.getVert_zero] using p.adj_getVert_succ (by omega : 0<p.length)
        have hxa:G.Adj x (p.getVert 1) := by
          have hh := p.adj_getVert_succ (by omega : 1<p.length)
          simpa only [←hanti] using hh.symm
        have has:p.getVert 1≠s := by intro he; exact hsout (he ▸ p.getVert_mem_support 1)
        have hat:p.getVert 1≠t := by intro he; exact htout (he ▸ p.getVert_mem_support 1)
        have hNx := cubic_neighbour_enumeration G (hreg x) hxa hsx.symm hxy
          has hat.symm hst.symm
        have hLen:p.length=2 := by
          by_contra hh
          have h3:3≤p.length := by omega
          have hx3:G.Adj x (p.getVert 3) := by
            simpa only [←hanti] using p.adj_getVert_succ (by omega : 2<p.length)
          have hu3:G.Adj u (p.getVert 3) := by
            rcases hNx _ hx3 with he|he|he
            · exact he.symm ▸ hua
            · exact he.symm ▸ hus
            · exact he.symm ▸ hut
          have hd := geodesic_dist_getVert p hp 0 3 (by omega) h3
          have hd3:G.dist u (p.getVert 3)=3 := by simpa [Nat.dist_zero_left] using hd
          have hd1:=SimpleGraph.dist_eq_one_iff_adj.mpr hu3
          omega
        have hux:u≠x := by
          intro he
          have hd:=geodesic_dist_getVert p hp 0 2 (by omega) hrp
          have heq:p.getVert 0=p.getVert 2 := by simpa only [Walk.getVert_zero,←hanti] using he
          rw [heq] at hd
          norm_num [Nat.dist_zero_left] at hd
        obtain ⟨w,hsw,htw,hwu,hwa,hwx⟩ := cubic_twins_full_square_bypass G hg hreg hall
          hux hst has hat hua hus hut hxa hsx.symm hxy
        have hwout:w∉p.support := by
          intro hm
          obtain ⟨k,hk,hkle⟩ := Walk.mem_support_iff_exists_getVert.mp hm
          rcases (show k=0∨k=1∨k=2 by omega) with hk0|hk1|hk2
          · exact hwu (by simpa [hk0] using hk.symm)
          · exact hwa (by simpa only [hk1] using hk.symm)
          · exact hwx (by simpa only [hk2,←hanti] using hk.symm)
        have hsw' : (G.induce {z|z∉p.support}).Adj ⟨s,hsout⟩ ⟨w,hwout⟩ := hsw
        have hwt' : (G.induce {z|z∉p.support}).Adj ⟨w,hwout⟩ ⟨t,htout⟩ := htw.symm
        exact hno (hsw'.reachable.trans hwt'.reachable)
      | cons h q => simp only [Walk.length_cons] at hql; omega
/-- Every finite connected cubic graph of ordinary girth four in which each
incident-neighbour pair lies on a square satisfies the complete deletion
property. No vertex or pair transitivity is assumed. -/
theorem hasGeodesicDeletion_of_cubic_full_square_links
    {V : Type*} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) [DecidableRel G.Adj] (hG:G.Connected)
    (hg:G.girth=4) (hreg:∀v,G.degree v=3)
    (hall:∀v a b,G.Adj v a→G.Adj v b→a≠b→MinimumCyclePair G v a b) :
    HasGeodesicDeletion G := by
  classical
  apply hasGeodesicDeletion_of_local_bypass G hG
  intro u v p hp
  let N := G.neighborFinset u \ p.support.toFinset
  have hn:0<N.card := by
    change 0<(G.neighborFinset u \ p.support.toFinset).card
    have hc:=surviving_neighbours_card_ge_degree_sub_one p hp
    have hd:=hreg u
    omega
  obtain ⟨s,hs⟩ := Finset.card_pos.mp hn
  have hus:G.Adj u s := (G.mem_neighborFinset u s).mp (Finset.mem_sdiff.mp hs).1
  have hsout:s∉p.support := fun h=>(Finset.mem_sdiff.mp hs).2 (List.mem_toFinset.mpr h)
  refine ⟨⟨s,hsout⟩,?_⟩
  intro t hut
  by_cases hst:s=t.val
  · subst s
    exact .refl _
  exact full_square_link_geodesic_bypass G hg hreg hall p hp hus hut hst hsout t.property
#print axioms hasGeodesicDeletion_of_cubic_full_square_links
#print axioms full_square_link_geodesic_bypass
#print axioms cubic_twins_full_square_bypass
#print axioms square_pair_common_neighbour
end GillibertGeodesicDeletion