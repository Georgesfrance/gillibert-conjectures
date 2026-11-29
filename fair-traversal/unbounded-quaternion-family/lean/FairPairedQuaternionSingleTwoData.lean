import Init

namespace GillibertFairTraversal.QuaternionSingleTwo
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

def word (i : Fin 7) := ["010101010201012121010101210201010121012101210201",
  "012021012121012021212021212021212021212021012121",
  "010102010121012021202121202120210101012101210201",
  "010120210121012021012101202101012021212021212021",
  "202101212101202102012021212021020120212120210201",
  "010102010201010120212021020120212021010102010201",
  "010101010201010101010201010101210101010101210201"][i.val]!
def A (i : Fin 7) : Int := ([7,6,6,6,5,5,7] : List Int)[i.val]!
def B (i : Fin 7) : Int := ([3,20,10,16,13,3,-1] : List Int)[i.val]!
def twist (i : Fin 7) : Int := ([4,10,7,8,9,8,2] : List Int)[i.val]!
def counts (i : Fin 7) (c : Fin 3) : Nat := ([[18,21,9],[10,18,20],[16,18,14],[14,18,16],[14,15,19],[20,15,13],[22,21,5]] : List (List Nat))[i.val]![c.val]!
def pair (g : Fin 5) (b : Bool) : Fin 7 :=
  Fin.ofNat _ (([[0,1],[2,3],[2,4],[5,3],[6,1]] : List (List Nat))[g.val]![if b then 0 else 1]!)
def lin (i : Fin 7) (j : Nat) := A i+B i*(j:Int)
def valid (p j : Nat) (g : Fin 5) : Prop := ∀ b : Bool,
    let i := pair g b
    (lin i j+2*twist i)%4=2 ∧ ¬(p:Int) ∣ lin i j
private instance (p j : Nat) (g : Fin 5) : Decidable (valid p j g) := by unfold valid; infer_instance

end GillibertFairTraversal.QuaternionSingleTwo
