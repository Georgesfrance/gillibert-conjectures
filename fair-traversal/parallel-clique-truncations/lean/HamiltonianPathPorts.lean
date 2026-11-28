import CliqueTruncationWeightedPorts

/-! Verified actual successive darts and joining ports of a base HP. -/

namespace GillibertFairTraversal.HamiltonianPathPorts

open SimpleGraph WeightedTruncationPorts

variable {V : Type*} (H : SimpleGraph V)

def outgoing {a b : V} (p : H.Walk a b) (i : Fin p.length) : H.Dart :=
  ⟨(p.getVert i.val, p.getVert (i.val + 1)), p.adj_getVert_succ i.isLt⟩

def incoming {a b : V} (p : H.Walk a b) (i : Fin (p.length + 1))
    (hi : 0 < i.val) : H.Dart :=
  (outgoing H p ⟨i.val - 1, by omega⟩).symm

theorem outgoing_fst {a b : V} (p : H.Walk a b) (i : Fin p.length) :
    (outgoing H p i).fst = p.getVert i.val := rfl

theorem outgoing_snd {a b : V} (p : H.Walk a b) (i : Fin p.length) :
    (outgoing H p i).snd = p.getVert (i.val + 1) := rfl

theorem incoming_fst {a b : V} (p : H.Walk a b) (i : Fin (p.length + 1))
    (hi : 0 < i.val) : (incoming H p i hi).fst = p.getVert i.val := by
  change p.getVert (i.val - 1 + 1) = p.getVert i.val
  congr 1
  omega

theorem incoming_snd {a b : V} (p : H.Walk a b) (i : Fin (p.length + 1))
    (hi : 0 < i.val) : (incoming H p i hi).snd = p.getVert (i.val - 1) := rfl

/-- Adjacent full-clique blocks join by actual dart reversal. -/
theorem outgoing_symm_eq_incoming {a b : V} (p : H.Walk a b) (i : Fin p.length) :
    (outgoing H p i).symm =
      incoming H p ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ (Nat.zero_lt_succ i.val) := by
  unfold incoming
  congr 2

variable [DecidableEq V]

/-- A true Hamiltonian path never forces equal entry and exit ports at an
interior visit. This uses path injectivity, not an unproved degree argument. -/
theorem interior_ports_ne {a b : V} (p : H.Walk a b) (hp : p.IsHamiltonian)
    (i : Fin (p.length + 1)) (hi : 0 < i.val) (hilast : i.val < p.length) :
    incoming H p i hi ≠ outgoing H p ⟨i.val, hilast⟩ := by
  intro h
  have hv := congrArg (fun x : H.Dart => x.snd) h
  change p.getVert (i.val - 1) = p.getVert (i.val + 1) at hv
  have hidx := hp.isPath.getVert_injOn
    (show i.val - 1 ≤ p.length by omega)
    (show i.val + 1 ≤ p.length by omega) hv
  omega

def outgoingPort {a b : V} (p : H.Walk a b)
    (i : Fin (p.length + 1)) (hi : i.val < p.length) : Fibre H (p.getVert i.val) :=
  ⟨outgoing H p ⟨i.val, hi⟩, rfl⟩

def incomingPort {a b : V} (p : H.Walk a b)
    (i : Fin (p.length + 1)) (hi : 0 < i.val) : Fibre H (p.getVert i.val) :=
  ⟨incoming H p i hi, incoming_fst H p i hi⟩

theorem interior_fibre_ports_ne {a b : V} (p : H.Walk a b) (hp : p.IsHamiltonian)
    (i : Fin (p.length + 1)) (hi : 0 < i.val) (hilast : i.val < p.length) :
    incomingPort H p i hi ≠ outgoingPort H p i hilast := by
  intro h
  exact interior_ports_ne H p hp i hi hilast (congrArg Subtype.val h)

variable [Fintype V] [DecidableRel H.Adj]

theorem hamiltonian_length_pos_of_degree {a b : V} (p : H.Walk a b)
    (hp : p.IsHamiltonian) (hdegree : 1 ≤ H.degree a) : 0 < p.length := by
  have hcard := H.degree_lt_card_verts a
  rw [hp.length_eq]
  omega

end GillibertFairTraversal.HamiltonianPathPorts

#print axioms GillibertFairTraversal.HamiltonianPathPorts.interior_ports_ne
