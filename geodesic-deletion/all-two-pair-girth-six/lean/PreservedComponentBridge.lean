import ComponentAvoidance

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- A component distinct from a departing tail survives the second deletion. -/
theorem outside_component_avoids_walk_after_removed_prefix
    {V : Type*} (G : SimpleGraph V) {u v a b y : V}
    (p : G.Walk u v) (hy : y ∉ p.support) (q : G.Walk a b)
    (k : ℕ) (hk : k ≤ q.length)
    (hprefix : ∀ j, j < k → q.getVert j ∈ p.support)
    (htail : ∀ j, k ≤ j → j ≤ q.length → q.getVert j ∉ p.support)
    (hseparate : ¬ (G.induce {s | s ∉ p.support}).Reachable
      ⟨y,hy⟩ ⟨q.getVert k,htail k (by omega) hk⟩) :
    outsideReachSet G p y hy ⊆ {s | s ∉ q.support} := by
  intro s hs hm
  obtain ⟨j,hj,hjl⟩ := Walk.mem_support_iff_exists_getVert.mp hm
  by_cases hjk : j < k
  · exact hs.choose (hj ▸ hprefix j hjk)
  have hreach := reachable_getVert_interval_in_induce q {s | s ∉ p.support} k j
    (by omega) hjl (fun l hkl hlj => htail l hkl (by omega))
  obtain ⟨_,hys⟩ := hs
  have hys' : (G.induce {s | s ∉ p.support}).Reachable
      ⟨y,hy⟩ ⟨q.getVert j,htail j (by omega) hjl⟩ := by
    simpa only [hj] using hys
  exact hseparate (hys'.trans hreach.symm)

/-- Minimal shorter-walk connectivity forces each survivor component to
touch the last endpoint, as well as the first endpoint. -/
theorem outside_component_touches_final_endpoint
    {V : Type*} (G : SimpleGraph V) {u v y : V}
    (p : G.Walk u v) (hp : p.length = G.dist u v) (hpos : 0 < p.length)
    (hmin : ∀ {a b} (r : G.Walk a b), r.length = G.dist a b → r.length < p.length →
      (G.induce {s | s ∉ r.support}).Connected)
    (hy : y ∉ p.support) :
    ∃ e, e ∈ outsideReachSet G p y hy ∧ G.Adj v e := by
  have hpr : p.reverse.length = G.dist v u := by simpa [SimpleGraph.dist_comm] using hp
  have hminR : ∀ {a b} (r : G.Walk a b), r.length = G.dist a b → r.length < p.reverse.length →
      (G.induce {s | s ∉ r.support}).Connected := by
    intro a b r hr hrl
    exact hmin r hr (by simpa using hrl)
  have hyR : y ∉ p.reverse.support := by simpa using hy
  obtain ⟨e,heR,hve,hyeR⟩ := minimal_failed_deletion_component_touches_endpoint p.reverse hpr
    (by simpa using hpos) hminR hyR
  have he : e ∉ p.support := by simpa using heR
  have hye : (G.induce {s | s ∉ p.support}).Reachable ⟨y,hy⟩ ⟨e,he⟩ := by
    let φ : (G.induce {s | s ∉ p.reverse.support}) →g (G.induce {s | s ∉ p.support}) :=
      { toFun := fun s => ⟨s.val,by intro h; exact s.property (by simpa using h)⟩,
        map_rel' := by intro x z h; exact h }
    exact hyeR.map φ
  exact ⟨e,⟨he,hye⟩,hve⟩

/-- An intact outside component reconnects any surviving prefix and suffix
of a geodesic whose shorter geodesics all have connected complements. -/
theorem preserved_component_bridges_prefix_and_suffix
    {V : Type*} (G : SimpleGraph V) {u v a b y : V}
    (p : G.Walk u v) (hp : p.length = G.dist u v) (hpos : 0 < p.length)
    (hmin : ∀ {x z} (r : G.Walk x z), r.length = G.dist x z → r.length < p.length →
      (G.induce {s | s ∉ r.support}).Connected)
    (hy : y ∉ p.support) (q : G.Walk a b)
    (hkeep : outsideReachSet G p y hy ⊆ {s | s ∉ q.support})
    (i j : ℕ) (hi : i ≤ p.length) (hj : j ≤ p.length)
    (hprefix : ∀ k, k ≤ i → p.getVert k ∉ q.support)
    (hsuffix : ∀ k, j ≤ k → k ≤ p.length → p.getVert k ∉ q.support) :
    (G.induce {s | s ∉ q.support}).Reachable
      ⟨p.getVert i,hprefix i (by omega)⟩ ⟨p.getVert j,hsuffix j (by omega) hj⟩ := by
  obtain ⟨e,he,hue,hye⟩ := minimal_failed_deletion_component_touches_endpoint p hp hpos hmin hy
  have heB : e ∈ outsideReachSet G p y hy := ⟨he,hye⟩
  obtain ⟨f,hfB,hvf⟩ := outside_component_touches_final_endpoint G p hp hpos hmin hy
  have hyeQ := outsideReachSet_reachable_in_induce_of_subset G p y hy {s | s ∉ q.support} hkeep heB
  have hyfQ := outsideReachSet_reachable_in_induce_of_subset G p y hy {s | s ∉ q.support} hkeep hfB
  have huQ : u ∉ q.support := by simpa only [Walk.getVert_zero] using hprefix 0 (by omega)
  have hvQ : v ∉ q.support := by simpa only [Walk.getVert_length] using hsuffix p.length hj (by omega)
  have hueQ : (G.induce {s | s ∉ q.support}).Adj ⟨u,huQ⟩ ⟨e,hkeep heB⟩ := hue
  have hvfQ : (G.induce {s | s ∉ q.support}).Adj ⟨v,hvQ⟩ ⟨f,hkeep hfB⟩ := hvf
  have huvQ := hueQ.reachable.trans ((hyeQ.symm.trans hyfQ).trans hvfQ.reachable.symm)
  have hleft := reachable_getVert_interval_in_induce p {s | s ∉ q.support} 0 i
    (by omega) hi (fun k _ hki => hprefix k hki)
  have hright := reachable_getVert_interval_in_induce p {s | s ∉ q.support} j p.length
    hj (by omega) (fun k hjk hkl => hsuffix k hjk hkl)
  have hleft' : (G.induce {s | s ∉ q.support}).Reachable
      ⟨u,huQ⟩ ⟨p.getVert i,hprefix i (by omega)⟩ := by
    simpa only [Walk.getVert_zero] using hleft
  have hright' : (G.induce {s | s ∉ q.support}).Reachable
      ⟨p.getVert j,hsuffix j (by omega) hj⟩ ⟨v,hvQ⟩ := by
    simpa only [Walk.getVert_length] using hright
  exact hleft'.symm.trans (huvQ.trans hright'.symm)

/-- If one possible last-endpoint survivor lies in a different component,
the other survivor necessarily belongs to the selected component. -/
theorem outside_component_contains_other_final_neighbour
    {V : Type*} (G : SimpleGraph V) {u v y a b : V}
    (p : G.Walk u v) (hp : p.length = G.dist u v) (hpos : 0 < p.length)
    (hmin : ∀ {x z} (r : G.Walk x z), r.length = G.dist x z → r.length < p.length →
      (G.induce {s | s ∉ r.support}).Connected)
    (hy : y ∉ p.support) (ha : a ∉ p.support)
    (hseparate : ¬ (G.induce {s | s ∉ p.support}).Reachable ⟨y,hy⟩ ⟨a,ha⟩)
    (hall : ∀ s, G.Adj v s → s ∈ p.support ∨ s=a ∨ s=b) :
    b ∈ outsideReachSet G p y hy := by
  obtain ⟨e,heB,hve⟩ := outside_component_touches_final_endpoint G p hp hpos hmin hy
  rcases hall e hve with he | he | he
  · exact (heB.choose he).elim
  · have hh : (G.induce {s | s ∉ p.support}).Reachable ⟨y,hy⟩ ⟨a,ha⟩ := by
      simpa only [he] using heB.choose_spec
    exact (hseparate hh).elim
  · exact he ▸ heB

#print axioms outside_component_avoids_walk_after_removed_prefix
#print axioms outside_component_touches_final_endpoint
#print axioms preserved_component_bridges_prefix_and_suffix
#print axioms outside_component_contains_other_final_neighbour
end GillibertGeodesicDeletion
