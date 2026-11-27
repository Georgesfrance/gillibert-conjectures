import LocalBypass
import GeodesicNeighbourBound

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Seven vertices suffice for connectedness when each vertex has at most
three distinct non-neighbours. -/
theorem connected_of_at_most_three_non_neighbours {V : Type*} [Fintype V] [DecidableEq V]
    (J : SimpleGraph V) [DecidableRel J.Adj]
    (hn : 7 ≤ Fintype.card V)
    (hbad : ∀ u, (Finset.univ.filter fun v => u ≠ v ∧ ¬ J.Adj u v).card ≤ 3) :
    J.Connected := by
  classical
  have hpc : J.Preconnected := by
    intro u v
    by_contra hnot
    let A := Finset.univ.filter fun a => J.Reachable u a
    let B := Finset.univ \ A
    have hA : A.card ≤ 3 := by
      apply (Finset.card_le_card ?_).trans (hbad v)
      intro a ha
      have hra : J.Reachable u a := (Finset.mem_filter.mp ha).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_,?_⟩
      · intro he
        exact hnot (by simpa [he] using hra)
      · intro hva
        exact hnot (hra.trans hva.reachable.symm)
    have hB : B.card ≤ 3 := by
      apply (Finset.card_le_card ?_).trans (hbad u)
      intro a ha
      have hra : ¬ J.Reachable u a := by
        intro hra
        exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hra⟩)
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_,?_⟩
      · intro he
        exact hra (by simp [← he])
      · intro hua
        exact hra hua.reachable
    have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    change B.card + A.card = Fintype.card V at hc
    omega
  let : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact ⟨hpc⟩

#print axioms connected_of_at_most_three_non_neighbours

theorem short_prefix_card_le_three {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (hp : p.length = G.dist u v) :
    (p.support.toFinset.filter fun z => G.dist u z ≤ 2).card ≤ 3 := by
  classical
  have hsub : (p.support.toFinset.filter fun z => G.dist u z ≤ 2) ⊆
      (Finset.range 3).image p.getVert := by
    intro z hz
    obtain ⟨hz,hshort⟩ := Finset.mem_filter.mp hz
    obtain ⟨n,hn,hnle⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hz)
    have hd := geodesic_dist_getVert p hp 0 n (by omega) hnle
    have hdist : G.dist u z = n := by
      simpa [hn,Nat.dist_eq_sub_of_le (Nat.zero_le n)] using hd
    exact Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr (by omega),hn⟩
  have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
  simpa using hc

theorem surviving_neighbours_card_ge_degree_sub_one {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} (p : G.Walk u v) (hp : p.length = G.dist u v) :
    G.degree u - 1 ≤ (G.neighborFinset u \ p.support.toFinset).card := by
  classical
  have hsub : G.neighborFinset u ∩ p.support.toFinset ⊆ {p.getVert 1} := by
    intro z hz
    obtain ⟨hzadj,hzsupport⟩ := Finset.mem_inter.mp hz
    have hadj := (G.mem_neighborFinset u z).mp hzadj
    obtain ⟨n,hn,hnle⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hzsupport)
    have hd := geodesic_dist_getVert p hp 0 n (by omega) hnle
    have hdist : G.dist u z = n := by
      simpa [hn,Nat.dist_eq_sub_of_le (Nat.zero_le n)] using hd
    have hn1 : n = 1 := by rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at hdist; omega
    exact Finset.mem_singleton.mpr (by simpa [hn1] using hn.symm)
  have hcard : (G.neighborFinset u ∩ p.support.toFinset).card ≤ 1 := by
    simpa using Finset.card_le_card hsub
  have hc := Finset.card_sdiff_add_card_inter (G.neighborFinset u) p.support.toFinset
  change (G.neighborFinset u \ p.support.toFinset).card +
    (G.neighborFinset u ∩ p.support.toFinset).card = G.degree u at hc
  omega

#print axioms short_prefix_card_le_three
#print axioms surviving_neighbours_card_ge_degree_sub_one

/-- An injective system of squares yields deletion of every geodesic at
minimum degree eight. The system need not be symmetric in its two neighbours. -/
theorem hasGeodesicDeletion_of_injective_squares {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (sq : V → V → V → V)
    (hinj : ∀ x s, Function.Injective (sq x s))
    (hleft : ∀ x s t, G.Adj x s → G.Adj x t → G.Adj s (sq x s t))
    (hright : ∀ x s t, G.Adj x s → G.Adj x t → G.Adj t (sq x s t))
    (hdeg : ∀ x, 8 ≤ G.degree x) : HasGeodesicDeletion G := by
  classical
  apply hasGeodesicDeletion_of_local_bypass G hG
  intro u v p hp
  let N := G.neighborFinset u \ p.support.toFinset
  have hncard : 7 ≤ N.card := by
    change 7 ≤ (G.neighborFinset u \ p.support.toFinset).card
    have hh := surviving_neighbours_card_ge_degree_sub_one p hp
    have hd := hdeg u
    omega
  have hadj (s : ↥N) : G.Adj u s.val :=
    (G.mem_neighborFinset u s.val).mp (Finset.mem_sdiff.mp s.property).1
  have hout (s : ↥N) : s.val ∉ p.support := by
    intro hs
    exact (Finset.mem_sdiff.mp s.property).2 (List.mem_toFinset.mpr hs)
  let J : SimpleGraph ↥N := SimpleGraph.fromRel fun s t => sq u s.val t.val ∉ p.support
  have hbad (s : ↥N) :
      (Finset.univ.filter fun t => s ≠ t ∧ ¬ J.Adj s t).card ≤ 3 := by
    let B := Finset.univ.filter fun t : ↥N => s ≠ t ∧ ¬ J.Adj s t
    have hsub : B.image (fun t => sq u s.val t.val) ⊆
        p.support.toFinset.filter (fun z => G.dist u z ≤ 2) := by
      intro z hz
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨_,hne,hnot⟩ := Finset.mem_filter.mp ht
      have hmem : sq u s.val t.val ∈ p.support := by
        by_contra hg
        apply hnot
        change s ≠ t ∧ (sq u s.val t.val ∉ p.support ∨ sq u t.val s.val ∉ p.support)
        exact ⟨hne,Or.inl hg⟩
      apply Finset.mem_filter.mpr
      refine ⟨List.mem_toFinset.mpr hmem,?_⟩
      have hd := G.dist_le (Walk.cons (hadj s)
        (Walk.cons (hleft u s.val t.val (hadj s) (hadj t)) Walk.nil))
      simpa using hd
    have hi : Function.Injective (fun t : ↥N => sq u s.val t.val) := by
      intro a b hab
      exact Subtype.ext ((hinj u s.val) hab)
    calc
      B.card = (B.image (fun t => sq u s.val t.val)).card :=
        (Finset.card_image_of_injective B hi).symm
      _ ≤ (p.support.toFinset.filter (fun z => G.dist u z ≤ 2)).card := Finset.card_le_card hsub
      _ ≤ 3 := short_prefix_card_le_three p hp
  have hJ : J.Connected := connected_of_at_most_three_non_neighbours J
    (by simpa using hncard) hbad
  have edgeLift {s t : ↥N} (hst : J.Adj s t) :
      (G.induce {z | z ∉ p.support}).Reachable ⟨s.val,hout s⟩ ⟨t.val,hout t⟩ := by
    change s ≠ t ∧ (sq u s.val t.val ∉ p.support ∨ sq u t.val s.val ∉ p.support) at hst
    rcases hst.2 with hgood | hgood
    · let z : {z | z ∉ p.support} := ⟨sq u s.val t.val,hgood⟩
      have e1 : (G.induce {z | z ∉ p.support}).Adj ⟨s.val,hout s⟩ z :=
        hleft u s.val t.val (hadj s) (hadj t)
      have e2 : (G.induce {z | z ∉ p.support}).Adj z ⟨t.val,hout t⟩ :=
        (hright u s.val t.val (hadj s) (hadj t)).symm
      exact e1.reachable.trans e2.reachable
    · let z : {z | z ∉ p.support} := ⟨sq u t.val s.val,hgood⟩
      have e1 : (G.induce {z | z ∉ p.support}).Adj ⟨s.val,hout s⟩ z :=
        hright u t.val s.val (hadj t) (hadj s)
      have e2 : (G.induce {z | z ∉ p.support}).Adj z ⟨t.val,hout t⟩ :=
        (hleft u t.val s.val (hadj t) (hadj s)).symm
      exact e1.reachable.trans e2.reachable
  have lift {s t : ↥N} (q : J.Walk s t) :
      (G.induce {z | z ∉ p.support}).Reachable ⟨s.val,hout s⟩ ⟨t.val,hout t⟩ := by
    induction q with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons h q ih => exact (edgeLift h).trans ih
  obtain ⟨r⟩ : Nonempty ↥N := Fintype.card_pos_iff.mp (by simpa using (by omega : 0 < N.card))
  refine ⟨⟨r.val,hout r⟩,?_⟩
  intro y hy
  let t : ↥N := ⟨y.val,Finset.mem_sdiff.mpr
    ⟨(G.mem_neighborFinset u y.val).mpr hy,fun hh => y.property (List.mem_toFinset.mp hh)⟩⟩
  obtain ⟨q⟩ := hJ.preconnected r t
  exact lift q

#print axioms hasGeodesicDeletion_of_injective_squares

/-- Every finite connected abelian Cayley graph of minimum degree eight
has the exact geodesic-deletion property. -/
theorem hasGeodesicDeletion_addCayley_of_degree_ge_eight
    {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (S : Set A) [DecidablePred (· ∈ S)]
    (hc : (SimpleGraph.addCayley S).Connected)
    (hd : ∀ x, 8 ≤ (SimpleGraph.addCayley S).degree x) :
    HasGeodesicDeletion (SimpleGraph.addCayley S) := by
  intro u v p hpath hp
  apply hasGeodesicDeletion_of_injective_squares (SimpleGraph.addCayley S) hc
    (fun x s t => s-x+t) ?_ ?_ ?_ hd p hpath hp
  · intro x s a b hab
    exact add_left_cancel hab
  · intro x s t _ hxt
    have ht := (SimpleGraph.addCayley_adj_add_iff_right
      (s := S) (u := x) (v := t) (d := s-x)).mpr hxt
    simpa only [sub_add_cancel] using ht
  · intro x s t hxs _
    have hs := (SimpleGraph.addCayley_adj_add_iff_right
      (s := S) (u := x) (v := s) (d := t-x)).mpr hxs
    simpa [sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using hs

#print axioms hasGeodesicDeletion_addCayley_of_degree_ge_eight

/-- The same result holds for normal Cayley graphs; normality is stated
explicitly as closure of the generating set under conjugation. -/
theorem hasGeodesicDeletion_normal_mulCayley_of_degree_ge_eight
    {A : Type*} [Group A] [Fintype A] [DecidableEq A]
    (S : Set A) [DecidablePred (· ∈ S)]
    (hnormal : ∀ d g, g ∈ S → d⁻¹*g*d ∈ S)
    (hc : (SimpleGraph.mulCayley S).Connected)
    (hd : ∀ x, 8 ≤ (SimpleGraph.mulCayley S).degree x) :
    HasGeodesicDeletion (SimpleGraph.mulCayley S) := by
  have hR (u v d : A) (huv : (SimpleGraph.mulCayley S).Adj u v) :
      (SimpleGraph.mulCayley S).Adj (u*d) (v*d) := by
    rw [SimpleGraph.mulCayley_adj] at huv ⊢
    refine ⟨fun he => huv.1 (mul_right_cancel he),?_⟩
    rcases huv.2 with h | h
    · left
      simpa [mul_assoc] using hnormal d (u⁻¹*v) h
    · right
      simpa [mul_assoc] using hnormal d (v⁻¹*u) h
  intro u v p hpath hp
  apply hasGeodesicDeletion_of_injective_squares (SimpleGraph.mulCayley S) hc
    (fun x s t => s*x⁻¹*t) ?_ ?_ ?_ hd p hpath hp
  · intro x s a b hab
    exact mul_left_cancel hab
  · intro x s t _ hxt
    have ht := (SimpleGraph.mulCayley_adj_mul_iff_right
      (s := S) (u := x) (v := t) (d := s*x⁻¹)).mpr hxt
    simpa [mul_assoc] using ht
  · intro x s t hxs _
    have hs := hR x s (x⁻¹*t) hxs
    simpa [mul_assoc] using hs

#print axioms hasGeodesicDeletion_normal_mulCayley_of_degree_ge_eight
end GillibertGeodesicDeletion
