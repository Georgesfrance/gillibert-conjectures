import FairCartesianColumnCounts

namespace GillibertFairTraversal.CartesianTraversal
open SimpleGraph
set_option backward.isDefEq.respectTransparency false
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Swap the coordinates of an actual product walk. -/
def swapWalk {a b : W × V} (p : (H.boxProd G).Walk a b) :
    (G.boxProd H).Walk a.swap b.swap :=
  p.map (boxProdComm H G).toHom

theorem swapWalk_isHamiltonian [DecidableEq V] [DecidableEq W]
    {a b : W × V} {p : (H.boxProd G).Walk a b} (hp : p.IsHamiltonian) :
    (swapWalk p).IsHamiltonian := by
  exact Walk.IsHamiltonian.map (boxProdComm H G).toHom (boxProdComm H G).bijective hp

theorem inRow_swap [DecidableEq V] [DecidableEq W]
    (y : W) (e : Sym2 V) (d : (H.boxProd G).Dart) :
    inRow y e ((boxProdComm H G).toHom.mapDart d)=inColumn y e d := rfl

theorem inColumn_swap [DecidableEq V] [DecidableEq W]
    (x : V) (e : Sym2 W) (d : (H.boxProd G).Dart) :
    inColumn x e ((boxProdComm H G).toHom.mapDart d)=inRow x e d := rfl

/-- Row coverage after swapping is the actual column coverage before it. -/
theorem swapWalk_inRow_count [DecidableEq V] [DecidableEq W]
    {a b : W × V} (p : (H.boxProd G).Walk a b) (y : W) (e : Sym2 V) :
    (swapWalk p).darts.countP (inRow y e)=p.darts.countP (inColumn y e) := by
  rw [swapWalk,Walk.darts_map,List.countP_map]
  rfl

/-- Column coverage after swapping is the actual row coverage before it. -/
theorem swapWalk_inColumn_count [DecidableEq V] [DecidableEq W]
    {a b : W × V} (p : (H.boxProd G).Walk a b) (x : V) (e : Sym2 W) :
    (swapWalk p).darts.countP (inColumn x e)=p.darts.countP (inRow x e) := by
  rw [swapWalk,Walk.darts_map,List.countP_map]
  rfl

#print axioms swapWalk_isHamiltonian
#print axioms swapWalk_inRow_count
#print axioms swapWalk_inColumn_count
end GillibertFairTraversal.CartesianTraversal
