import CompleteGraphHeavyHamiltonianPath

/-!
Locally certified with Lean 4.33.1; see the paired clean check log.
Intended theorem: preserve the edges of an actual simple F-path while
extending in the complete graph to a Hamiltonian path with degree(F)+1
edges of a proper nonzero regular graph F. Endpoints may change.
-/

namespace GillibertFairTraversal.RegularLayerExtension

open SimpleGraph CompleteHeavyPath

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (F : SimpleGraph V) [DecidableRel F.Adj]

/-- Maximize over BOTH endpoints while preserving the actual seed subwalk. -/
def IsSeedLongest {a b u v : V} (p : F.Walk a b) (q : F.Walk u v) : Prop :=
  p.IsSubwalk q ∧ q.IsPath ∧
    ∀ (u' v' : V) (r : F.Walk u' v'), r.IsPath → p.IsSubwalk r → r.length ≤ q.length

omit [DecidableEq V] in
theorem exists_seed_longest {a b : V} (p : F.Walk a b) (hp : p.IsPath) :
    ∃ (u v : V) (q : F.Walk u v), IsSeedLongest F p q := by
  classical
  let s : Set ℕ := {n | ∃ (u v : V) (q : F.Walk u v),
    q.IsPath ∧ p.IsSubwalk q ∧ q.length = n}
  have hs : s.Finite := Set.Finite.subset (Set.finite_le_nat F.edgeFinset.card)
    fun n ⟨_, _, _, hq, _, hn⟩ ↦ hn ▸ hq.isTrail.length_le_card_edgeFinset
  obtain ⟨_, ⟨⟨u, v, q, hq, hsub, _⟩, hmax⟩⟩ :=
    hs.exists_maximal ⟨p.length, ⟨a, b, p, hp, p.isSubwalk_rfl, rfl⟩⟩
  refine ⟨u, v, q, hsub, hq, ?_⟩
  intro u' v' r hr hpr
  have := hmax ⟨u', v', r, hr, hpr, rfl⟩
  omega

omit [Fintype V] [DecidableRel F.Adj] in
theorem seed_longest_end_neighbours {a b u v : V}
    {p : F.Walk a b} {q : F.Walk u v} (hq : IsSeedLongest F p q)
    {x : V} (hvx : F.Adj v x) : x ∈ q.support := by
  by_contra hx
  have hr := hq.2.1.concat hx hvx
  have hle := hq.2.2 u x (q.concat hvx) hr (hq.1.concat hvx)
  simp only [Walk.length_concat] at hle
  omega

omit [Fintype V] [DecidableRel F.Adj] in
theorem seed_longest_start_neighbours {a b u v : V}
    {p : F.Walk a b} {q : F.Walk u v} (hq : IsSeedLongest F p q)
    {x : V} (hux : F.Adj u x) : x ∈ q.support := by
  by_contra hx
  have hr : (Walk.cons hux.symm q).IsPath := hq.2.1.cons hx
  have hle := hq.2.2 x v (Walk.cons hux.symm q) hr (hq.1.cons hux.symm)
  simp only [Walk.length_cons] at hle
  omega

/-- Complete-graph extension retaining an actual seed subwalk and its heavy count. -/
theorem complete_extension_preserving_seed {a b : V}
    (p : (⊤ : SimpleGraph V).Walk a b) (hp : p.IsPath) :
    ∃ (u v : V) (q : (⊤ : SimpleGraph V).Walk u v),
      q.IsHamiltonian ∧ p.IsSubwalk q ∧ heavyCount F p ≤ heavyCount F q := by
  classical
  let K : SimpleGraph V := ⊤
  let s : Set ℕ := {n | ∃ (u v : V) (q : K.Walk u v), q.IsPath ∧
    p.IsSubwalk q ∧ heavyCount F p ≤ heavyCount F q ∧ q.length = n}
  have hs : s.Finite := Set.Finite.subset (Set.finite_le_nat K.edgeFinset.card)
    fun n ⟨_, _, _, hq, _, _, hn⟩ ↦ hn ▸ hq.isTrail.length_le_card_edgeFinset
  obtain ⟨_, ⟨⟨u, v, q, hq, hsub, hcount, _⟩, hmax⟩⟩ :=
    hs.exists_maximal ⟨p.length, ⟨a, b, p, hp, p.isSubwalk_rfl, le_rfl, rfl⟩⟩
  have hfull : ∀ x, x ∈ q.support := by
    intro x
    by_contra hx
    have hvx : K.Adj v x := fun he => hx (he ▸ q.end_mem_support)
    have hr := hq.concat hx hvx
    have hc : heavyCount F p ≤ heavyCount F (q.concat hvx) :=
      hcount.trans (heavyCount_concat_le F q hvx)
    have hle := hmax ⟨u, x, q.concat hvx, hr, hsub.concat hvx, hc, rfl⟩
    simp only [Walk.length_concat] at hle
    omega
  exact ⟨u, v, q, hq.isHamiltonian_of_mem hfull, hsub, hcount⟩

theorem seed_longest_degree_le_length {a b u v : V}
    {p : F.Walk a b} {q : F.Walk u v} (hq : IsSeedLongest F p q) :
    F.degree v ≤ q.length := by
  classical
  have hs : F.neighborFinset v ⊆ q.support.toFinset.erase v := by
    intro x hx
    have hvx := (F.mem_neighborFinset v x).mp hx
    exact Finset.mem_erase.mpr ⟨hvx.ne.symm, by
      simpa using seed_longest_end_neighbours F hq hvx⟩
  have hcard : (q.support.toFinset.erase v).card = q.length := by
    rw [Finset.card_erase_of_mem (by simp),
      List.toFinset_card_of_nodup hq.2.1.support_nodup, Walk.length_support]
    omega
  calc
    F.degree v = (F.neighborFinset v).card := rfl
    _ ≤ (q.support.toFinset.erase v).card := Finset.card_le_card hs
    _ = q.length := hcard

/-- In the exact-degree case a fresh F-edge exists completely outside q.
Both endpoints are closed under F-neighbours by maximality with free ends. -/
theorem fresh_edge_of_seed_longest_degree_eq {f : ℕ}
    (hreg : ∀ x, F.degree x = f) (hf : 1 ≤ f)
    (hproper : f + 1 < Fintype.card V) {a b u v : V}
    {p : F.Walk a b} {q : F.Walk u v} (hq : IsSeedLongest F p q)
    (hlen : q.length = f) :
    ∃ x y, x ∉ q.support ∧ y ∉ q.support ∧ F.Adj x y := by
  classical
  have huv : u ≠ v := by
    intro he
    have hnil := hq.2.1.nil_iff_eq.mpr he
    cases hnil
    simp only [Walk.length_nil] at hlen
    omega
  have hex : ∃ x, x ∉ q.support := by
    by_contra hnone
    have hfull : ∀ x, x ∈ q.support := by
      intro x
      by_contra hx
      exact hnone ⟨x, hx⟩
    have hc := (hq.2.1.isHamiltonian_of_mem hfull).length_eq
    omega
  obtain ⟨x, hx⟩ := hex
  by_contra hnone
  have hs : F.neighborFinset x ⊆ (q.support.toFinset.erase u).erase v := by
    intro y hy
    have hxy : F.Adj x y := (F.mem_neighborFinset x y).mp hy
    have hymem : y ∈ q.support := by
      by_contra hyfresh
      exact hnone ⟨x, y, hx, hyfresh, hxy⟩
    have hyu : y ≠ u := by
      intro he
      subst y
      exact hx (seed_longest_start_neighbours F hq hxy.symm)
    have hyv : y ≠ v := by
      intro he
      subst y
      exact hx (seed_longest_end_neighbours F hq hxy.symm)
    exact Finset.mem_erase.mpr ⟨hyv, Finset.mem_erase.mpr ⟨hyu, by simpa using hymem⟩⟩
  have hu : u ∈ q.support.toFinset := by simp
  have hv : v ∈ q.support.toFinset.erase u := by simp [huv.symm]
  have hcard : ((q.support.toFinset.erase u).erase v).card = f - 1 := by
    rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hu,
      List.toFinset_card_of_nodup hq.2.1.support_nodup, Walk.length_support, hlen]
    omega
  have hle := Finset.card_le_card hs
  rw [F.card_neighborFinset_eq_degree, hreg, hcard] at hle
  omega

/-- Preserve the edges of an actual simple F-seed while completing it to
a genuine Hamiltonian path with at least degree(F)+1 F-edges. -/
theorem exists_hamiltonian_extension_with_surplus {f : ℕ}
    (hreg : ∀ x, F.degree x = f) (hf : 1 ≤ f)
    (hproper : f + 1 < Fintype.card V) {a b : V}
    (p : F.Walk a b) (hp : p.IsPath) :
    ∃ (u v : V) (r : (⊤ : SimpleGraph V).Walk u v),
      r.IsHamiltonian ∧ p.edges ⊆ r.edges ∧ f + 1 ≤ heavyCount F r := by
  classical
  have finish : ∀ {s t : V} (A : (⊤ : SimpleGraph V).Walk s t), A.IsPath →
      p.edges ⊆ A.edges → f + 1 ≤ heavyCount F A →
      ∃ (u v : V) (r : (⊤ : SimpleGraph V).Walk u v),
        r.IsHamiltonian ∧ p.edges ⊆ r.edges ∧ f + 1 ≤ heavyCount F r := by
    intro s t A hA he hc
    obtain ⟨u, v, r, hr, hsub, hcount⟩ := complete_extension_preserving_seed F A hA
    exact ⟨u, v, r, hr, fun e he₀ => hsub.edges_subset (he he₀), hc.trans hcount⟩
  obtain ⟨u, v, q, hq⟩ := exists_seed_longest F p hp
  have hqmap : (q.mapLe (show F ≤ ⊤ from le_top)).IsPath := by
    apply Walk.IsPath.mk'
    simpa only [Walk.support_mapLe_eq_support] using hq.2.1.support_nodup
  have hseed : p.edges ⊆ (q.mapLe (show F ≤ ⊤ from le_top)).edges := by
    rw [Walk.edges_mapLe_eq_edges]
    exact hq.1.edges_subset
  have hdeg := seed_longest_degree_le_length F hq
  rw [hreg] at hdeg
  by_cases hlong : f + 1 ≤ q.length
  · apply finish (q.mapLe le_top) hqmap hseed
    simpa only [heavyCount_mapLe] using hlong
  have hlen : q.length = f := by omega
  obtain ⟨x, y, hx, hy, hxy⟩ :=
    fresh_edge_of_seed_longest_degree_eq F hreg hf hproper hq hlen
  have hvx : (⊤ : SimpleGraph V).Adj v x :=
    fun he => hx (he ▸ q.end_mem_support)
  have hxyTop : (⊤ : SimpleGraph V).Adj x y := hxy.ne
  let A := ((q.mapLe (show F ≤ ⊤ from le_top)).concat hvx).concat hxyTop
  have hfirst : ((q.mapLe (show F ≤ ⊤ from le_top)).concat hvx).IsPath :=
    hqmap.concat (by simpa only [Walk.support_mapLe_eq_support] using hx) hvx
  have hA : A.IsPath := by
    apply hfirst.concat _ hxyTop
    simp only [Walk.support_concat, List.mem_append, List.mem_singleton,
      Walk.support_mapLe_eq_support, not_or]
    exact ⟨hy, hxy.ne.symm⟩
  have he : p.edges ⊆ A.edges := by
    intro e he
    have hqe : e ∈ q.edges := by
      simpa only [Walk.edges_mapLe_eq_edges] using hseed he
    simp [A, Walk.edges_concat, hqe]
  have hc : f + 1 ≤ heavyCount F A := by
    rw [show heavyCount F A =
      heavyCount F ((q.mapLe (show F ≤ ⊤ from le_top)).concat hvx) + 1 from
        heavyCount_concat_heavy F _ hxyTop hxy]
    have hle := heavyCount_concat_le F (q.mapLe (show F ≤ ⊤ from le_top)) hvx
    rw [heavyCount_mapLe, hlen] at hle
    omega
  exact finish A hA he hc

end GillibertFairTraversal.RegularLayerExtension

#print axioms GillibertFairTraversal.RegularLayerExtension.exists_hamiltonian_extension_with_surplus
