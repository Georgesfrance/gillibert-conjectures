import EvenPairGeodesicDeletion
import MinimumCyclePairSupply

namespace GillibertGeodesicDeletion
open SimpleGraph

private theorem ff_cycle_copy {V : Type*} {G : SimpleGraph V} {u v : V}
    (c : G.Walk u u) (hc : c.IsCycle) (he : u = v) : (c.copy he he).IsCycle := by
  cases he
  exact hc

private theorem ff_path_copy {V : Type*} {G : SimpleGraph V} {u v x y : V}
    (p : G.Walk u v) (hp : p.IsPath) (hx : u = x) (hy : v = y) :
    (p.copy hx hy).IsPath := by
  cases hx
  cases hy
  exact hp

/-- The antipode fixed here is forced by this specific failed bypass,
not by an abstract uniqueness assumption on arbitrary FF cycles. -/
theorem even_failed_bypass_stabilizer_fixes_antipode
    {V : Type*} {G : SimpleGraph V} {u v s t : V}
    (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hus : G.Adj u s) (hut : G.Adj u t)
    (hsout : s ∉ p.support) (htout : t ∉ p.support)
    (hno : ¬ (G.induce {z | z ∉ p.support}).Reachable ⟨s,hsout⟩ ⟨t,htout⟩)
    (hpair : MinimumCyclePair G u s t) (r : ℕ) (hg : G.girth = 2*r)
    (φ : G ≃g G) (hu : φ u = u)
    (hperm : (φ s=s ∧ φ t=t) ∨ (φ s=t ∧ φ t=s)) :
    φ (p.getVert r) = p.getVert r := by
  classical
  obtain ⟨q,hc,hmin⟩ := minimumCyclePair_supplies_path G u s t hus hut hpair
  let c := (q.cons hus).concat hut.symm
  have hlen : c.length = 2*r := hmin.trans hg
  have hfirst : c.getVert 1 = s := by simp [c,Walk.concat_cons]
  have hlast : c.reverse.getVert 1 = t := by
    simp only [c,Walk.reverse_concat,Walk.getVert_cons_succ,Walk.getVert_zero]
  have hanti := source_even_antipode_of_no_bypass p hp hus hut hsout htout hno r hg
    c hc hlen (Or.inl ⟨hfirst,hlast⟩)
  let d : G.Walk u u := (c.map φ.toHom).copy hu hu
  have hd : d.IsCycle := ff_cycle_copy _ (hc.map φ.injective) hu
  have hdlen : d.length = c.length := by simp [d]
  have hdget (i : ℕ) : d.getVert i = φ (c.getVert i) := by simp [d]
  have hdfirst : d.getVert 1 = φ s := by rw [hdget,hfirst]
  have hdlast : d.reverse.getVert 1 = φ t := by
    rw [Walk.getVert_reverse,hdlen,hdget]
    simpa only [Walk.getVert_reverse] using congrArg φ hlast
  have hdpair : (d.getVert 1=s ∧ d.reverse.getVert 1=t) ∨
      (d.getVert 1=t ∧ d.reverse.getVert 1=s) := by
    simpa only [hdfirst,hdlast] using hperm
  have hdanti := source_even_antipode_of_no_bypass p hp hus hut hsout htout hno r hg
    d hd (hdlen.trans hlen) hdpair
  calc
    φ (p.getVert r) = φ (c.getVert r) := congrArg φ hanti.symm
    _ = d.getVert r := (hdget r).symm
    _ = p.getVert r := hdanti

theorem matching_fixed_root_preserves_other_neighbour_pair
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u s t : V}
    (hdeg : G.degree u = 3) (m : V → V) (hm : G.Adj u (m u))
    (hus : G.Adj u s) (hut : G.Adj u t) (hst : s ≠ t)
    (hsm : s ≠ m u) (htm : t ≠ m u)
    (φ : G ≃g G) (hu : φ u = u) (hmu : φ (m u) = m u) :
    (φ s=s ∧ φ t=t) ∨ (φ s=t ∧ φ t=s) := by
  obtain ⟨a,_,has,hat,hall⟩ := even_third_neighbour_of_degree_three G u s t hdeg hus hut hst
  have ham : a = m u := by
    rcases hall (m u) hm with he | he | he
    · exact False.elim (hsm he.symm)
    · exact False.elim (htm he.symm)
    · exact he.symm
  have hsimage : φ s = s ∨ φ s = t := by
    have ha : G.Adj u (φ s) := by simpa only [hu] using φ.map_rel_iff.mpr hus
    rcases hall (φ s) ha with he | he | he
    · exact Or.inl he
    · exact Or.inr he
    · exact False.elim (hsm (φ.injective ((he.trans ham).trans hmu.symm)))
  have htimage : φ t = s ∨ φ t = t := by
    have ha : G.Adj u (φ t) := by simpa only [hu] using φ.map_rel_iff.mpr hut
    rcases hall (φ t) ha with he | he | he
    · exact Or.inl he
    · exact Or.inr he
    · exact False.elim (htm (φ.injective ((he.trans ham).trans hmu.symm)))
  rcases hsimage with he | he
  · rcases htimage with ht | ht
    · exact False.elim (hst (φ.injective (he.trans ht.symm)))
    · exact Or.inl ⟨he,ht⟩
  · rcases htimage with ht | ht
    · exact Or.inr ⟨he,ht⟩
    · exact False.elim (hst (φ.injective (he.trans ht.symm)))

/-- A geodesic beginning with the invariant matching edge cannot have a
failed FF bypass when local stabilizers can move every other neighbour.
The short tail uniqueness uses length r-1, strictly below half-girth. -/
theorem even_factor_pair_bypass_after_matching_first_edge
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ x, G.degree x = 3) (r : ℕ) (hr : 2 ≤ r) (hg : G.girth = 2*r)
    (m : V → V) (hm : ∀ x, G.Adj x (m x)) (hi : Function.Involutive m)
    (heq : ∀ (φ : G ≃g G) x, m (φ x) = φ (m x))
    (hswap : ∀ x y, G.Adj x y → y ≠ m x → ∃ φ : G ≃g G, φ x=x ∧ φ y≠y)
    {u v s t : V} (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hfirst : p.getVert 1 = m u)
    (hus : G.Adj u s) (hut : G.Adj u t)
    (hsout : s ∉ p.support) (htout : t ∉ p.support)
    (hpair : MinimumCyclePair G u s t) :
    (G.induce {z | z ∉ p.support}).Reachable ⟨s,hsout⟩ ⟨t,htout⟩ := by
  classical
  by_contra hno
  obtain ⟨q,hc,hmin⟩ := minimumCyclePair_supplies_path G u s t hus hut hpair
  have hlen : ((q.cons hus).concat hut.symm).length = 2*r := hmin.trans hg
  have hdata := minimum_even_cycle_antipode_of_no_bypass p hp hus hut hsout htout hno
    q hc r hlen hmin
  have hrp : r ≤ p.length := hdata.1
  have hsm : s ≠ m u := by
    intro hh
    exact hsout (by rw [hh,← hfirst]; exact p.getVert_mem_support 1)
  have htm : t ≠ m u := by
    intro hh
    exact htout (by rw [hh,← hfirst]; exact p.getVert_mem_support 1)
  have hfixAnti (φ : G ≃g G) (hu : φ u = u) : φ (p.getVert r) = p.getVert r := by
    have hmu : φ (m u) = m u := by rw [← heq φ u,hu]
    have hperm := matching_fixed_root_preserves_other_neighbour_pair G (hreg u) m (hm u)
      hus hut hpair.1 hsm htm φ hu hmu
    exact even_failed_bypass_stabilizer_fixes_antipode p hp hus hut hsout htout hno hpair r hg φ hu hperm
  have hmfirst : m (p.getVert 1) = u := by rw [hfirst,hi u]
  have hne2 : p.getVert 2 ≠ m (p.getVert 1) := by
    rw [hmfirst]
    intro hh
    have he : p.getVert 0 = p.getVert 2 := by simpa only [Walk.getVert_zero] using hh.symm
    have hv := (p.isPath_of_length_eq_dist hp).getVert_injOn
      (by omega : 0 ≤ p.length) (by omega : 2 ≤ p.length) he
    omega
  obtain ⟨φ,hφ1,hφ2⟩ := hswap (p.getVert 1) (p.getVert 2)
    (p.adj_getVert_succ (by omega : 1 < p.length)) hne2
  have hφu : φ u = u := by
    have hh := heq φ (p.getVert 1)
    rw [hφ1,hmfirst] at hh
    exact hh.symm
  have hφr := hfixAnti φ hφu
  have hend : (p.drop 1).getVert (r-1) = p.getVert r := by
    rw [Walk.drop_getVert,show 1+(r-1)=r by omega]
  let R : G.Walk (p.getVert 1) (p.getVert r) := ((p.drop 1).take (r-1)).copy rfl hend
  have hRL : R.length = r-1 := by
    simp only [R,Walk.length_copy,Walk.take_length,Walk.drop_length]
    omega
  have hRpath : R.IsPath := by
    have hshort := SimpleGraph.length_eq_dist_of_subwalk hp
      (((p.drop 1).isSubwalk_take (r-1)).trans (p.isSubwalk_drop 1))
    have hraw := ((p.drop 1).take (r-1)).isPath_of_length_eq_dist hshort
    exact ff_path_copy _ hraw rfl hend
  let S : G.Walk (p.getVert 1) (p.getVert r) := (R.map φ.toHom).copy hφ1 hφr
  have hSpath : S.IsPath := ff_path_copy _ (hRpath.map φ.injective) hφ1 hφr
  have hSL : S.length = r-1 := by simp only [S,Walk.length_copy,Walk.length_map,hRL]
  have hRS : R = S := paths_eq_of_sum_length_lt_girth hRpath hSpath (by omega)
  have hR1 : R.getVert 1 = p.getVert 2 := by
    simp only [R,Walk.getVert_copy,Walk.take_getVert,Nat.min_eq_right (by omega : 1 ≤ r-1),
      Walk.drop_getVert]
  have hS1 : S.getVert 1 = φ (R.getVert 1) := by simp [S]
  have hh := congrArg (fun w : G.Walk (p.getVert 1) (p.getVert r) => w.getVert 1) hRS
  rw [hS1,hR1] at hh
  exact hφ2 hh.symm

#print axioms even_failed_bypass_stabilizer_fixes_antipode
#print axioms matching_fixed_root_preserves_other_neighbour_pair
#print axioms even_factor_pair_bypass_after_matching_first_edge
end GillibertGeodesicDeletion
