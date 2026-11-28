import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- A real two-edge alternative route keeps a connected graph connected
after removal of the direct endpoint pair, whether or not that pair was an edge. -/
theorem connected_delete_edge_of_two_edge_route
    {V : Type*} (G : SimpleGraph V) (hG : G.Connected) {x y w : V}
    (hxw : G.Adj x w) (hwy : G.Adj w y) :
    (G.deleteEdges {s(x,y)}).Connected := by
  classical
  have avoid (e : Sym2 V) (hw : w ∈ e) : e ∉ ({s(x,y)} : Set (Sym2 V)) := by
    intro he
    have heq : e = s(x,y) := Set.mem_singleton_iff.mp he
    have hwxy : w ∈ s(x,y) := heq ▸ hw
    simp [hxw.ne.symm,hwy.ne] at hwxy
  have h1 : (G.deleteEdges {s(x,y)}).Adj x w :=
    SimpleGraph.deleteEdges_adj.mpr ⟨hxw,avoid s(x,w) (by simp)⟩
  have h2 : (G.deleteEdges {s(x,y)}).Adj w y :=
    SimpleGraph.deleteEdges_adj.mpr ⟨hwy,avoid s(w,y) (by simp)⟩
  have hreach := h1.reachable.trans h2.reachable
  have hnot : ¬ G.IsBridge s(x,y) := by
    intro hb
    exact (SimpleGraph.isBridge_iff.mp hb) hreach
  exact hG.connected_delete_edge_of_not_isBridge hnot

#print axioms connected_delete_edge_of_two_edge_route
end GillibertGeodesicDeletion
