import OddCycleSelection

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Any equivariant endomap of a finite vertex-transitive set is a
permutation. Neighbourhood or degree assumptions are unnecessary. -/
theorem equivariant_function_bijective_of_vertex_transitive
    {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x=y)
    (f : V → V) (hequiv : ∀ (φ : G ≃g G) x, f (φ x)=φ (f x)) :
    Function.Bijective f := by
  classical
  obtain ⟨u⟩ := ‹Nonempty V›
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨φ,hφ⟩ := hVT (f u) y
    exact ⟨φ u,(hequiv φ u).trans hφ⟩
  exact ⟨Finite.injective_iff_surjective.mpr hsurj,hsurj⟩

/-- Forward closure of a finite walk support under an injective selected
cycle-neighbour gives a selected predecessor of its root on that walk. -/
theorem selected_cycle_predecessor
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u : V}
    (f : V → V) (hinj : Function.Injective f) (c : G.Walk u u)
    (hsel : ∀ x ∈ c.support, c.toSubgraph.Adj x (f x)) :
    ∃ z, c.toSubgraph.Adj u z ∧ f z=u := by
  classical
  let S := c.support.toFinset
  have hclosed : ∀ x ∈ S, f x ∈ S := by
    intro x hx
    have hx' : x ∈ c.support := by simpa [S] using hx
    have ha := hsel x hx'
    have hmem := c.mem_verts_toSubgraph.mp (c.toSubgraph.edge_vert ha.symm)
    simpa [S] using hmem
  have hsub : S.image f ⊆ S := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact hclosed x hx
  have hcard : (S.image f).card=S.card := Finset.card_image_of_injective S hinj
  have heq : S.image f=S := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hu : u ∈ S.image f := by rw [heq]; simp [S]
  obtain ⟨z,hz,hzu⟩ := Finset.mem_image.mp hu
  have hz' : z ∈ c.support := by simpa [S] using hz
  refine ⟨z,?_,hzu⟩
  have hh := (hsel z hz').symm
  simpa only [hzu] using hh

/-- Two distinct minimum-cycle neighbour pairs sharing the selected
neighbour force that selection to be mutual. No cycle counts are used. -/
theorem selected_neighbour_mutual_of_two_cycle_pairs
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u : V}
    (f : V → V) (hinj : Function.Injective f)
    (c d : G.Walk u u) (s t : V) (hst : s ≠ t)
    (hC : c.toSubgraph.neighborSet u={f u,s})
    (hD : d.toSubgraph.neighborSet u={f u,t})
    (hcsel : ∀ x ∈ c.support, c.toSubgraph.Adj x (f x))
    (hdsel : ∀ x ∈ d.support, d.toSubgraph.Adj x (f x)) :
    f (f u)=u := by
  obtain ⟨z,hcz,hzu⟩ := selected_cycle_predecessor f hinj c hcsel
  obtain ⟨w,hdw,hwu⟩ := selected_cycle_predecessor f hinj d hdsel
  have hwz : w=z := hinj (hwu.trans hzu.symm)
  have hzc : z=f u ∨ z=s := by
    have hh : z ∈ c.toSubgraph.neighborSet u := hcz
    simpa only [hC,Set.mem_insert_iff,Set.mem_singleton_iff] using hh
  have hzd : z=f u ∨ z=t := by
    have hh : z ∈ d.toSubgraph.neighborSet u := hwz ▸ hdw
    simpa only [hD,Set.mem_insert_iff,Set.mem_singleton_iff] using hh
  have hz : z=f u := by
    rcases hzc with hz | hz
    · exact hz
    · rcases hzd with he | he
      · exact he
      · exact False.elim (hst (hz.symm.trans he))
  simpa only [hz] using hzu

/-- An involutive selected neighbour used by an entire cycle forces the
cycle length to be even, irrespective of the ambient vertex degrees. -/
theorem even_length_of_cycle_with_involutive_selection
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u : V}
    (f : V → V) (hinv : Function.Involutive f)
    (c : G.Walk u u) (hc : c.IsCycle)
    (hsel : ∀ x ∈ c.support, c.toSubgraph.Adj x (f x)) : Even c.length := by
  classical
  let S := c.support.toFinset
  have hclosed (x : V) (hx : x ∈ S) : f x ∈ S := by
    have hx' : x ∈ c.support := by simpa [S] using hx
    have ha := hsel x hx'
    simpa [S] using c.mem_verts_toSubgraph.mp (c.toSubgraph.edge_vert ha.symm)
  let fS : S → S := fun x => ⟨f x.val,hclosed x.val x.property⟩
  have hiS : Function.Involutive fS := by intro x; apply Subtype.ext; exact hinv x.val
  have hnS : ∀ x : S, fS x ≠ x := by
    intro x he
    have hxS : x.val ∈ c.support.toFinset := x.property
    have hx : x.val ∈ c.support := List.mem_toFinset.mp hxS
    have ha := c.toSubgraph.adj_sub (hsel x.val hx)
    exact ha.ne (congrArg Subtype.val he).symm
  have hev := even_card_of_fixedpointfree_involution fS hiS hnS
  have hfin : c.support.toFinset=c.support.tail.toFinset := by
    rw [← c.cons_tail_support,List.toFinset_cons]
    exact Finset.insert_eq_of_mem (List.mem_toFinset.mpr (c.end_mem_tail_support hc.not_nil))
  have hcard : S.card=c.length := by
    change c.support.toFinset.card=c.length
    rw [hfin,List.toFinset_card_of_nodup hc.support_nodup]
    simp
  simpa only [Fintype.card_coe,hcard] using hev

#print axioms equivariant_function_bijective_of_vertex_transitive
#print axioms selected_neighbour_mutual_of_two_cycle_pairs
#print axioms even_length_of_cycle_with_involutive_selection
/-- The two-edge local cycle-link configuration is incompatible with odd
cycle length when its middle-neighbour selection is injective. This is
the count-free core of the cubic odd-girth trichotomy. -/
theorem no_odd_two_pair_cycle_selection
    {V : Type*} [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    (g : ℕ) (hodd : Odd g) (f : V → V) (hinj : Function.Injective f)
    (hpairs : ∀ u, ∃ (s t : V) (c d : G.Walk u u),
      s ≠ t ∧ c.IsCycle ∧ d.IsCycle ∧ c.length=g ∧ d.length=g ∧
      c.toSubgraph.neighborSet u={f u,s} ∧ d.toSubgraph.neighborSet u={f u,t})
    (hsel : ∀ u (c : G.Walk u u), c.IsCycle → c.length=g →
      ∀ x ∈ c.support, c.toSubgraph.Adj x (f x)) : False := by
  classical
  have hinv : Function.Involutive f := by
    intro u
    obtain ⟨s,t,c,d,hst,hc,hd,hcl,hdl,hNc,hNd⟩ := hpairs u
    exact selected_neighbour_mutual_of_two_cycle_pairs f hinj c d s t hst hNc hNd
      (hsel u c hc hcl) (hsel u d hd hdl)
  obtain ⟨u⟩ := ‹Nonempty V›
  obtain ⟨s,t,c,d,hst,hc,hd,hcl,hdl,hNc,hNd⟩ := hpairs u
  have hev := even_length_of_cycle_with_involutive_selection f hinv c hc (hsel u c hc hcl)
  have hevg : Even g := hcl ▸ hev
  obtain ⟨a,ha⟩ := hevg
  obtain ⟨b,hb⟩ := hodd
  omega

#print axioms no_odd_two_pair_cycle_selection
end GillibertGeodesicDeletion
