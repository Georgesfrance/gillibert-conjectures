import EndpointDeletionTools
import GeodesicEndpointReturnSupport
namespace GillibertGeodesicDeletion
open SimpleGraph

/-- The ambient vertices in one component after deleting a walk. -/
def outsideReachSet {V : Type*} (G : SimpleGraph V) {u v : V}
    (p : G.Walk u v) (x : V) (hx : x ∉ p.support) : Set V :=
  {z | ∃ hz : z ∉ p.support,
    (G.induce {w | w ∉ p.support}).Reachable ⟨x,hx⟩ ⟨z,hz⟩}

theorem outsideReachSet_self {V : Type*} (G : SimpleGraph V) {u v : V}
    (p : G.Walk u v) (x : V) (hx : x ∉ p.support) :
    x ∈ outsideReachSet G p x hx := ⟨hx,Reachable.refl _⟩

theorem outsideReachSet_not_mem_support {V : Type*} (G : SimpleGraph V) {u v : V}
    (p : G.Walk u v) (x : V) (hx : x ∉ p.support) {z : V}
    (hz : z ∈ outsideReachSet G p x hx) : z ∉ p.support := hz.choose

theorem outsideReachSet_adj_closed {V : Type*} (G : SimpleGraph V) {u v : V}
    (p : G.Walk u v) (x : V) (hx : x ∉ p.support) {z w : V}
    (hz : z ∈ outsideReachSet G p x hx) (hw : w ∉ p.support) (hzw : G.Adj z w) :
    w ∈ outsideReachSet G p x hx := by
  obtain ⟨hzout,hreach⟩ := hz
  exact ⟨hw,hreach.trans (Adj.reachable hzw)⟩

theorem walk_endpoint_mem_of_adj_closed {V : Type*} {G : SimpleGraph V}
    (S : Set V) (hc : ∀ ⦃x y⦄, x ∈ S → G.Adj x y → y ∈ S)
    {x y : V} (p : G.Walk x y) (hx : x ∈ S) : y ∈ S := by
  induction p with
  | nil => exact hx
  | cons h p ih => exact ih (hc hx h)

/-- A proper nonempty corner closed under surviving edges witnesses failure
of connectivity; no minimal-cut assertion is involved. -/
theorem not_connected_induce_of_closed_corner {V : Type*} (G : SimpleGraph V)
    (S T : Set V) (hST : S ⊆ T)
    (hx : ∃ x, x ∈ S) (hy : ∃ y, y ∈ T ∧ y ∉ S)
    (hc : ∀ ⦃x y⦄, x ∈ S → y ∈ T → G.Adj x y → y ∈ S) :
    ¬ (G.induce T).Connected := by
  intro hconn
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy,hyn⟩ := hy
  obtain ⟨p⟩ := hconn.preconnected ⟨x,hST hx⟩ ⟨y,hy⟩
  exact hyn (walk_endpoint_mem_of_adj_closed {z : T | z.val ∈ S}
    (fun _ _ hz he => hc hz (Subtype.prop _) he) p hx)

theorem not_mem_outsideReachSet_of_reachable_to_forbidden
    {V : Type*} (G : SimpleGraph V) {u v : V}
    (p : G.Walk u v) (x b y : V) (hx : x∉p.support)
    (hb : b∉p.support) (hy : y∉p.support)
    (hnot : ¬ (G.induce {w | w∉p.support}).Reachable ⟨x,hx⟩ ⟨b,hb⟩)
    (hby : (G.induce {w | w∉p.support}).Reachable ⟨b,hb⟩ ⟨y,hy⟩) :
    y∉outsideReachSet G p x hx := by
  rintro ⟨_,hxy⟩
  exact hnot (hxy.trans hby.symm)
/-- The original far endpoint survives the shorter corner path. -/
theorem endpoint_not_mem_endpointReturnPrefix
    {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (hp : p.length=G.dist u v)
    (a : ℕ) (ha : a<p.length)
    (q : G.Walk (p.getVert a) w) (hq : q.length=G.dist (p.getVert a) w)
    (t : ℕ) (ht : t≤q.length) (hcontact : q.getVert t=v) :
    v∉(endpointReturnPrefix p a q t).support := by
  let R := endpointReturnPrefix p a q t
  have hlen := (endpointReturnPrefix_geodesic p hp a ha q hq t ht hcontact).1
  intro hm
  obtain ⟨k,hk,hkle⟩ := Walk.mem_support_iff_exists_getVert.mp hm
  have hd := G.dist_le (R.take k)
  have he : R.getVert k=v := hk
  simp only [Walk.take_length] at hd
  rw [he] at hd
  have htake : (R.take k).length≤R.length := by simp only [Walk.take_length]; omega
  rw [←hp] at hd
  omega

/-- Exact corner closure at an endpoint return. The placement hypotheses are
explicit, so this does not assume an uncrossing theorem for arbitrary cuts. -/
theorem endpoint_return_corner_closed
    {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (hp : p.length=G.dist u v)
    (a : ℕ) (ha : a<p.length)
    (q : G.Walk (p.getVert a) w) (hq : q.length=G.dist (p.getVert a) w)
    (t : ℕ) (ht : t≤q.length) (hcontact : q.getVert t=v)
    (hfirst : ∀ j,0<j→j<t→q.getVert j∉p.support)
    (A C : Set V)
    (hAc : ∀ ⦃x y⦄,x∈A→y∉p.support→G.Adj x y→y∈A)
    (hCc : ∀ ⦃x y⦄,x∈C→y∉q.support→G.Adj x y→y∈C)
    (hPmiddle : ∀ k,a<k→k<p.length→p.getVert k∉C)
    (hQtail : ∀ j,t<j→j≤q.length→q.getVert j∉A)
    (hend : ∀ x,x∈A∩C→¬G.Adj x v) :
    ∀ ⦃x y⦄,x∈A∩C→y∉(endpointReturnPrefix p a q t).support→
      G.Adj x y→y∈A∩C := by
  intro x y hx hy hxy
  have hnotP : y∉p.support := by
    intro hm
    obtain ⟨k,hk,hkle⟩ := Walk.mem_support_iff_exists_getVert.mp hm
    by_cases hka : k≤a
    · apply hy
      apply (Walk.mem_support_append_iff _ _).mpr
      left
      apply Walk.mem_support_iff_exists_getVert.mpr
      refine ⟨k,?_,?_⟩
      · simpa [Walk.take_getVert,Nat.min_eq_right hka] using hk
      · simp only [Walk.take_length]; omega
    by_cases hkl : k=p.length
    · have hey : y=v := by simpa [hkl] using hk.symm
      exact hend x hx (hey ▸ hxy)
    have hyQ : y∉q.support := by
      rw [←hk]
      exact geodesic_first_endpoint_return_intersection p hp a ha q hq t ht hcontact
        hfirst k hkle (by omega) hkl
    have hyC := hCc hx.2 hyQ hxy
    exact hPmiddle k (by omega) (by omega) (hk ▸ hyC)
  have hnotQ : y∉q.support := by
    intro hm
    obtain ⟨j,hj,hjle⟩ := Walk.mem_support_iff_exists_getVert.mp hm
    by_cases hjt : j<t
    · apply hy
      apply (Walk.mem_support_append_iff _ _).mpr
      right
      apply Walk.mem_support_iff_exists_getVert.mpr
      refine ⟨j,?_,?_⟩
      · simpa [Walk.take_getVert,Nat.min_eq_right (by omega : j≤t-1)] using hj
      · simp only [Walk.take_length]; omega
    by_cases hje : j=t
    · have hey : y=v := by simpa [hje,hcontact] using hj.symm
      exact hend x hx (hey ▸ hxy)
    exact hQtail j (by omega) hjle (hj ▸ hAc hx.1 hnotP hxy)
  exact ⟨hAc hx.1 hnotP hxy,hCc hx.2 hnotQ hxy⟩
/-- Once the actual component placements and endpoint saturation are supplied,
the corner produces a strictly shorter bad geodesic, with both endpoints deleted. -/
theorem shorter_bad_geodesic_of_endpoint_return_corner
    {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (hp : p.length=G.dist u v)
    (a : ℕ) (ha : a<p.length)
    (q : G.Walk (p.getVert a) w) (hq : q.length=G.dist (p.getVert a) w)
    (t : ℕ) (ht : t≤q.length) (hcontact : q.getVert t=v)
    (hfirst : ∀ j,0<j→j<t→q.getVert j∉p.support)
    (A C : Set V) (hAP : ∀x∈A,x∉p.support) (hCQ : ∀x∈C,x∉q.support)
    (hne : ∃x,x∈A∩C)
    (hAc : ∀ ⦃x y⦄,x∈A→y∉p.support→G.Adj x y→y∈A)
    (hCc : ∀ ⦃x y⦄,x∈C→y∉q.support→G.Adj x y→y∈C)
    (hPmiddle : ∀ k,a<k→k<p.length→p.getVert k∉C)
    (hQtail : ∀ j,t<j→j≤q.length→q.getVert j∉A)
    (hend : ∀ x,x∈A∩C→¬G.Adj x v) :
    (endpointReturnPrefix p a q t).length<p.length ∧
    (endpointReturnPrefix p a q t).length=
      G.dist u (q.getVert (t-1)) ∧
    ¬ (G.induce {z | z∉(endpointReturnPrefix p a q t).support}).Connected := by
  have hg := endpointReturnPrefix_geodesic p hp a ha q hq t ht hcontact
  refine ⟨by omega,hg.2,?_⟩
  apply not_connected_induce_of_closed_corner G (A∩C)
    {z | z∉(endpointReturnPrefix p a q t).support} ?_ hne ?_
    (endpoint_return_corner_closed p hp a ha q hq t ht hcontact hfirst
      A C hAc hCc hPmiddle hQtail hend)
  · intro z hz hm
    rcases (Walk.mem_support_append_iff _ _).mp hm with hzp | hzq
    · exact hAP z hz.1 ((p.isSubwalk_take a).support_subset hzp)
    · exact hCQ z hz.2 ((q.isSubwalk_take (t-1)).support_subset hzq)
  · refine ⟨v,endpoint_not_mem_endpointReturnPrefix p hp a ha q hq t ht hcontact,?_⟩
    intro hv
    exact hAP v hv.1 p.end_mem_support
#print axioms shorter_bad_geodesic_of_endpoint_return_corner
#print axioms endpoint_return_corner_closed
#print axioms endpoint_not_mem_endpointReturnPrefix
#print axioms outsideReachSet_adj_closed
#print axioms not_connected_induce_of_closed_corner
end GillibertGeodesicDeletion