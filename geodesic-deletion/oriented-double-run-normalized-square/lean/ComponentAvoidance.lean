import EndpointReturnCornerTools
namespace GillibertGeodesicDeletion
open SimpleGraph

/-- A whole surviving component contained in another survival set retains
all its internal reachability after the second deletion. -/
theorem outsideReachSet_reachable_in_induce_of_subset
    {V : Type*} (G : SimpleGraph V) {u v : V} (p : G.Walk u v)
    (x : V) (hx : x∉p.support) (T : Set V)
    (hAT : outsideReachSet G p x hx ⊆ T)
    {y : V} (hy : y∈outsideReachSet G p x hx) :
    (G.induce T).Reachable ⟨x,hAT (outsideReachSet_self G p x hx)⟩ ⟨y,hAT hy⟩ := by
  obtain ⟨hyout,⟨r⟩⟩ := hy
  let φ : (G.induce {z|z∉p.support}) →g G :=
    { toFun := Subtype.val, map_rel' := by intro a b h; exact h }
  let R := r.map φ
  have hRT : ∀z∈R.support,z∈T := by
    intro z hz
    change z∈(r.map φ).support at hz
    rw [Walk.support_map] at hz
    obtain ⟨zH,hzr,rfl⟩ := List.mem_map.mp hz
    obtain ⟨k,hk,hkl⟩ := Walk.mem_support_iff_exists_getVert.mp hzr
    apply hAT
    refine ⟨zH.property,?_⟩
    exact ⟨(r.take k).copy rfl hk⟩
  exact ⟨R.induce T hRT⟩

#print axioms outsideReachSet_reachable_in_induce_of_subset
end GillibertGeodesicDeletion