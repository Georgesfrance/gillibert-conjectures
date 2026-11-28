import SquareBypass
import ThreePointPeriod

namespace GillibertGeodesicDeletion
open SimpleGraph

private theorem card_left_le_of_cross_sums {A W : Type*} [AddCommGroup A]
    [DecidableEq A] [DecidableEq W] (val : W → A) (hinj : Function.Injective val)
    (R T : Finset W) (K : Finset A) (hT : T.Nonempty)
    (cross : ∀ s ∈ R, ∀ t ∈ T, val s + val t ∈ K) : R.card ≤ K.card := by
  obtain ⟨t,ht⟩ := hT
  have hi : Function.Injective (fun s => val s + val t) := by
    intro a b hab
    exact hinj (add_right_cancel hab)
  rw [← Finset.card_image_of_injective R hi]
  apply Finset.card_le_card
  intro z hz
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hz
  exact cross s hs t ht

/-- If sums of vertices in different components are confined to a three-point
set, disconnection on at least five vertices forces a nonzero translation
period of that set. -/
theorem disconnected_sum_graph_has_nonzero_period {A : Type*} [AddCommGroup A]
    [DecidableEq A] (U K : Finset A) (hU : 5 ≤ U.card) (hK : K.card ≤ 3)
    (hdis : ¬ (SimpleGraph.fromRel (fun s t : ↥U => s.val+t.val ∉ K)).Preconnected) :
    K.card = 3 ∧ ∃ h : A, h ≠ 0 ∧ ∀ k ∈ K, h+k ∈ K := by
  classical
  let J : SimpleGraph ↥U := SimpleGraph.fromRel fun s t => s.val+t.val ∉ K
  change ¬ ∀ s t : ↥U, J.Reachable s t at hdis
  push Not at hdis
  obtain ⟨u,v,hnot⟩ := hdis
  let R := Finset.univ.filter fun s : ↥U => J.Reachable u s
  let T := Finset.univ \ R
  have hR : R.Nonempty := ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,.refl _⟩⟩
  have hT : T.Nonempty := by
    refine ⟨v,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩⟩
    intro hv
    exact hnot (Finset.mem_filter.mp hv).2
  have cross : ∀ s ∈ R, ∀ t ∈ T, s.val+t.val ∈ K := by
    intro s hs t ht
    have hrs : J.Reachable u s := (Finset.mem_filter.mp hs).2
    have hrt : ¬ J.Reachable u t := by
      intro hr
      exact (Finset.mem_sdiff.mp ht).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩)
    have hst : s ≠ t := by
      intro he
      exact hrt (he ▸ hrs)
    by_contra hk
    have hadj : J.Adj s t := by
      change s ≠ t ∧ (s.val+t.val ∉ K ∨ t.val+s.val ∉ K)
      exact ⟨hst,Or.inl hk⟩
    exact hrt (hrs.trans hadj.reachable)
  have hRc : R.card ≤ 3 :=
    (card_left_le_of_cross_sums Subtype.val Subtype.val_injective R T K hT cross).trans hK
  have cross' : ∀ t ∈ T, ∀ s ∈ R, t.val+s.val ∈ K := by
    intro t ht s hs
    simpa only [add_comm] using cross s hs t ht
  have hTc : T.card ≤ 3 :=
    (card_left_le_of_cross_sums Subtype.val Subtype.val_injective T R K hR cross').trans hK
  have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ R)
  change T.card + R.card = Fintype.card ↥U at hc
  have hc' : T.card + R.card = U.card := by simpa using hc
  obtain ⟨P,Q,hP,hQ,hcross⟩ : ∃ (P Q : Finset ↥U), 2 ≤ P.card ∧ Q.card = 3 ∧
      (∀ s ∈ P, ∀ t ∈ Q, s.val+t.val ∈ K) := by
    by_cases he : R.card = 3
    · exact ⟨T,R,by omega,he,cross'⟩
    · exact ⟨R,T,by omega,by omega,cross⟩
  obtain ⟨s,hs,t,ht,hst⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
  have hi (s : ↥U) : Function.Injective (fun z : ↥U => s.val+z.val) := by
    intro a b hab
    exact Subtype.val_injective (add_left_cancel hab)
  have himage (s : ↥U) (hs : s ∈ P) : Q.image (fun z => s.val+z.val) = K := by
    have hsub : Q.image (fun z => s.val+z.val) ⊆ K := by
      intro z hz
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
      exact hcross s hs q hq
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_image_of_injective Q (hi s),hQ]
    exact hK
  have hKcard : K.card = 3 := by
    rw [← himage s hs,Finset.card_image_of_injective Q (hi s),hQ]
  refine ⟨hKcard,t.val-s.val,?_,?_⟩
  · intro he
    exact hst (Subtype.ext (sub_eq_zero.mp he)).symm
  · intro k hk
    have him : k ∈ Q.image (fun z => s.val+z.val) := by rwa [himage s hs]
    obtain ⟨q,hq,hqk⟩ := Finset.mem_image.mp him
    have he : (t.val-s.val)+k = t.val+q.val := by rw [← hqk]; abel
    rw [he]
    exact hcross t ht q hq

#print axioms disconnected_sum_graph_has_nonzero_period

/-- A three-vertex short prefix of a geodesic cannot have a nonzero additive
translation period in a graph invariant under reflection in each vertex. -/
theorem short_geodesic_prefix_has_no_period {A : Type*} [AddCommGroup A]
    [DecidableEq A] (G : SimpleGraph A)
    (hinv : ∀ x y, G.Adj x y → G.Adj x (x+x-y))
    {u v : A} (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hcard : (p.support.toFinset.filter fun z => G.dist u z ≤ 2).card = 3)
    (h : A) (hh : h ≠ 0)
    (hperiod : ∀ k ∈ p.support.toFinset.filter (fun z => G.dist u z ≤ 2),
      h+k ∈ p.support.toFinset.filter (fun z => G.dist u z ≤ 2)) : False := by
  classical
  let K := p.support.toFinset.filter fun z => G.dist u z ≤ 2
  have hc : K.card ≤ p.length+1 := by
    calc
      K.card ≤ p.support.toFinset.card := Finset.card_filter_le _ _
      _ ≤ p.support.length := List.toFinset_card_le _
      _ = p.length+1 := p.length_support
  have hl : 2 ≤ p.length := by change K.card = 3 at hcard; omega
  have hget (i : ℕ) (hi : i ≤ 2) : p.getVert i ∈ K := by
    apply Finset.mem_filter.mpr
    refine ⟨List.mem_toFinset.mpr (p.getVert_mem_support i),?_⟩
    have hd := geodesic_dist_getVert p hp 0 i (by omega) (by omega)
    have he : G.dist u (p.getVert i) = i := by
      simpa [Nat.dist_eq_sub_of_le (Nat.zero_le i)] using hd
    omega
  have hKeq : K = {u,p.getVert 1,p.getVert 2} := by
    ext z
    simp only [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro hz
      obtain ⟨hz,hshort⟩ := Finset.mem_filter.mp hz
      obtain ⟨n,hn,hnle⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hz)
      have hd := geodesic_dist_getVert p hp 0 n (by omega) hnle
      have he : G.dist u z = n := by
        simpa [hn,Nat.dist_eq_sub_of_le (Nat.zero_le n)] using hd
      have hn2 : n ≤ 2 := by omega
      rcases (by omega : n=0 ∨ n=1 ∨ n=2) with hn0 | hn1 | hn2
      · left
        simpa [hn0] using hn.symm
      · right; left
        simpa [hn1] using hn.symm
      · right; right
        simpa [hn2] using hn.symm
    · rintro (rfl | rfl | rfl)
      · simpa using hget 0 (by omega)
      · exact hget 1 (by omega)
      · exact hget 2 (by omega)
  let a := p.getVert 1-u
  let b := p.getVert 2-u
  have hadj : G.Adj u (p.getVert 1) := by
    simpa using p.adj_getVert_succ (by omega : 0 < p.length)
  have h12 : G.Adj (p.getVert 1) (p.getVert 2) :=
    p.adj_getVert_succ (by omega : 1 < p.length)
  have hd2 : G.dist u (p.getVert 2) = 2 := by
    simpa [Nat.dist_eq_sub_of_le (by omega : 0 ≤ 2)] using
      geodesic_dist_getVert p hp 0 2 (by omega) hl
  have ha : a ≠ 0 := by
    intro he
    have h1 : p.getVert 1 = u := sub_eq_zero.mp he
    exact hadj.ne h1.symm
  have hb : b ≠ 0 := by
    intro he
    have h2 : p.getVert 2 = u := sub_eq_zero.mp he
    simp [h2] at hd2
  have hab : a ≠ b := by
    intro he
    have h12eq : p.getVert 1 = p.getVert 2 := by
      simpa only [a,b,sub_add_cancel] using congrArg (fun z => z+u) he
    exact h12.ne h12eq
  have hop : b = -a := three_point_translation_forces_opposites a b h ha hb hab hh (by
    intro z hz
    have hzK : z+u ∈ K := by
      rw [hKeq]
      rcases hz with rfl | rfl | rfl <;> simp [a,b]
    have hnext := hperiod (z+u) hzK
    change h+(z+u) ∈ K at hnext
    rw [hKeq] at hnext
    simp only [Finset.mem_insert,Finset.mem_singleton] at hnext
    rcases hnext with he | he | he
    · left
      calc
        h+z = (h+(z+u))-u := by abel
        _ = 0 := by rw [he]; simp
    · right; left
      calc
        h+z = (h+(z+u))-u := by abel
        _ = a := by rw [he]
    · right; right
      calc
        h+z = (h+(z+u))-u := by abel
        _ = b := by rw [he])
  have he2 : p.getVert 2 = u+u-p.getVert 1 := by
    have he : (p.getVert 2-u)+u = (-(p.getVert 1-u))+u := congrArg (fun z => z+u) hop
    calc
      p.getVert 2 = (p.getVert 2-u)+u := by abel
      _ = (-(p.getVert 1-u))+u := he
      _ = u+u-p.getVert 1 := by abel
  have hedge : G.Adj u (p.getVert 2) := he2 ▸ hinv u (p.getVert 1) hadj
  have hd1 := SimpleGraph.dist_eq_one_iff_adj.mpr hedge
  omega

#print axioms short_geodesic_prefix_has_no_period

/-- The abelian threshold improves from eight to six: disconnected local
square bypasses would force an impossible three-point prefix period. -/
theorem hasGeodesicDeletion_addCayley_of_degree_ge_six
    {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (S : Set A) [DecidablePred (· ∈ S)]
    (hc : (SimpleGraph.addCayley S).Connected)
    (hd : ∀ x, 6 ≤ (SimpleGraph.addCayley S).degree x) :
    HasGeodesicDeletion (SimpleGraph.addCayley S) := by
  classical
  let G := SimpleGraph.addCayley S
  have hinv (x y : A) (hxy : G.Adj x y) : G.Adj x (x+x-y) := by
    have ht := (SimpleGraph.addCayley_adj_add_iff_right
      (s := S) (u := y) (v := x) (d := x-y)).mpr hxy.symm
    simpa [sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using ht
  have hleft (x s t : A) (_ : G.Adj x s) (hxt : G.Adj x t) : G.Adj s (s-x+t) := by
    have ht := (SimpleGraph.addCayley_adj_add_iff_right
      (s := S) (u := x) (v := t) (d := s-x)).mpr hxt
    simpa only [sub_add_cancel] using ht
  have hright (x s t : A) (hxs : G.Adj x s) (_ : G.Adj x t) : G.Adj t (s-x+t) := by
    have ht := (SimpleGraph.addCayley_adj_add_iff_right
      (s := S) (u := x) (v := s) (d := t-x)).mpr hxs
    simpa [sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using ht
  apply hasGeodesicDeletion_of_local_bypass G hc
  intro u v p hp
  let N := G.neighborFinset u \ p.support.toFinset
  have hn : 5 ≤ N.card := by
    change 5 ≤ (G.neighborFinset u \ p.support.toFinset).card
    have hnc := surviving_neighbours_card_ge_degree_sub_one p hp
    have hdc : 6 ≤ G.degree u := hd u
    omega
  let Kshort := p.support.toFinset.filter fun z => G.dist u z ≤ 2
  let K := Kshort.image fun z => z+u
  have hi : Function.Injective (fun z : A => z+u) := by
    intro a b he
    exact add_right_cancel he
  have hK : K.card ≤ 3 := by
    rw [Finset.card_image_of_injective Kshort hi]
    exact short_prefix_card_le_three p hp
  let J : SimpleGraph ↥N := SimpleGraph.fromRel fun s t => s.val+t.val ∉ K
  have hJ : J.Preconnected := by
    by_contra hdis
    obtain ⟨hKc,h,hh,hperiod⟩ := disconnected_sum_graph_has_nonzero_period N K hn hK hdis
    have hshortcard : Kshort.card = 3 := by
      simpa only [K,Finset.card_image_of_injective Kshort hi] using hKc
    have hshortperiod : ∀ k ∈ Kshort, h+k ∈ Kshort := by
      intro k hk
      have hku : k+u ∈ K := Finset.mem_image.mpr ⟨k,hk,rfl⟩
      have hnext := hperiod (k+u) hku
      obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hnext
      have heq : z = h+k := add_right_cancel (by simpa only [add_assoc] using he)
      simpa only [heq] using hz
    exact short_geodesic_prefix_has_no_period G hinv p hp hshortcard h hh hshortperiod
  have hadj (s : ↥N) : G.Adj u s.val :=
    (G.mem_neighborFinset u s.val).mp (Finset.mem_sdiff.mp s.property).1
  have hout (s : ↥N) : s.val ∉ p.support := by
    intro hs
    exact (Finset.mem_sdiff.mp s.property).2 (List.mem_toFinset.mpr hs)
  have square_out (s t : ↥N) (hnot : s.val+t.val ∉ K) : s.val-u+t.val ∉ p.support := by
    intro hw
    have hdist := G.dist_le (Walk.cons (hadj s)
      (Walk.cons (hleft u s.val t.val (hadj s) (hadj t)) Walk.nil))
    have hwK : s.val-u+t.val ∈ Kshort :=
      Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hw,by simpa using hdist⟩
    apply hnot
    exact Finset.mem_image.mpr ⟨s.val-u+t.val,hwK,by abel⟩
  have edgeLift {s t : ↥N} (hst : J.Adj s t) :
      (G.induce {z | z ∉ p.support}).Reachable ⟨s.val,hout s⟩ ⟨t.val,hout t⟩ := by
    change s ≠ t ∧ (s.val+t.val ∉ K ∨ t.val+s.val ∉ K) at hst
    have hnot : s.val+t.val ∉ K := by
      rcases hst.2 with h | h
      · exact h
      · simpa only [add_comm] using h
    let z : {z | z ∉ p.support} := ⟨s.val-u+t.val,square_out s t hnot⟩
    have e1 : (G.induce {z | z ∉ p.support}).Adj ⟨s.val,hout s⟩ z :=
      hleft u s.val t.val (hadj s) (hadj t)
    have e2 : (G.induce {z | z ∉ p.support}).Adj z ⟨t.val,hout t⟩ :=
      (hright u s.val t.val (hadj s) (hadj t)).symm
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
  obtain ⟨q⟩ := hJ r t
  exact lift q

#print axioms hasGeodesicDeletion_addCayley_of_degree_ge_six
end GillibertGeodesicDeletion
