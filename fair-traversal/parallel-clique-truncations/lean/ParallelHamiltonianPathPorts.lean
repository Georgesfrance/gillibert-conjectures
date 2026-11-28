import ParallelCliqueTruncationWeightedPorts
import HamiltonianPathPorts

/-! Verified genuine successive parallel ports of a base HP. -/

namespace GillibertFairTraversal.ParallelPathPorts
open SimpleGraph ParallelWeightedPorts
variable {V : Type} (H : SimpleGraph V) (m : ℕ)

def outgoing {a b : V} (p : H.Walk a b) (i : Fin p.length) (copy : Fin m) : ParallelPort H m :=
  (HamiltonianPathPorts.outgoing H p i,copy)

def incoming {a b : V} (p : H.Walk a b) (i : Fin (p.length+1))
    (hi : 0 < i.val) (copy : Fin m) : ParallelPort H m :=
  (HamiltonianPathPorts.incoming H p i hi,copy)

theorem outgoing_fst {a b : V} (p : H.Walk a b) (i : Fin p.length) (copy : Fin m) :
    (outgoing H m p i copy).1.fst = p.getVert i.val := rfl

theorem incoming_fst {a b : V} (p : H.Walk a b) (i : Fin (p.length+1))
    (hi : 0 < i.val) (copy : Fin m) :
    (incoming H m p i hi copy).1.fst = p.getVert i.val :=
  HamiltonianPathPorts.incoming_fst H p i hi

theorem outgoing_mate_eq_incoming {a b : V} (p : H.Walk a b)
    (i : Fin p.length) (copy : Fin m) :
    parallelMate H m (outgoing H m p i copy) =
      incoming H m p ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩ (Nat.zero_lt_succ i.val) copy := by
  apply Prod.ext
  · exact HamiltonianPathPorts.outgoing_symm_eq_incoming H p i
  · rfl

variable [DecidableEq V]

def outgoingPort {a b : V} (p : H.Walk a b) (i : Fin (p.length+1))
    (hi : i.val < p.length) (copy : Fin m) : Fibre H m (p.getVert i.val) :=
  ⟨outgoing H m p ⟨i.val,hi⟩ copy,rfl⟩

def incomingPort {a b : V} (p : H.Walk a b) (i : Fin (p.length+1))
    (hi : 0 < i.val) (copy : Fin m) : Fibre H m (p.getVert i.val) :=
  ⟨incoming H m p i hi copy,incoming_fst H m p i hi copy⟩

theorem interior_fibre_ports_ne {a b : V} (p : H.Walk a b) (hp : p.IsHamiltonian)
    (i : Fin (p.length+1)) (hi : 0 < i.val) (hilast : i.val < p.length) (copy : Fin m) :
    incomingPort H m p i hi copy ≠ outgoingPort H m p i hilast copy := by
  intro he
  have hh := congrArg (fun x : Fibre H m (p.getVert i.val) => x.val.1) he
  exact HamiltonianPathPorts.interior_ports_ne H p hp i hi hilast hh

end GillibertFairTraversal.ParallelPathPorts

#print axioms GillibertFairTraversal.ParallelPathPorts.outgoing_mate_eq_incoming
#print axioms GillibertFairTraversal.ParallelPathPorts.interior_fibre_ports_ne
