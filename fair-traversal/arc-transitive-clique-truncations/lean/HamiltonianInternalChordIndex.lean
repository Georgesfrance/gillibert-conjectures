import HamiltonianPathPorts
import InternalHamiltonianPivot

/-!
Verified: obtain a genuine internal chord index from the base HP,
then derive all entry/exit inequalities needed by HIGH from path
injectivity. No chord or port inequality is postulated at the final
existence theorem.
-/

namespace GillibertFairTraversal.HamiltonianChordIndex

open SimpleGraph HamiltonianPathPorts WeightedTruncationPorts

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj]

theorem exists_internal_chord_index {a b : V} (p : H.Walk a b)
    (hp : p.IsHamiltonian) (hd : 4 ≤ H.degree a) :
    ∃ j : Fin (p.length+1), 2 ≤ j.val ∧ j.val < p.length ∧
      H.Adj (p.getVert 0) (p.getVert j.val) := by
  obtain ⟨u,q,r,hau,hqr,hql,hrn,_,_,_⟩ :=
    exists_internal_hamiltonian_pivot H p hp hd
  have hrpos : 0 < r.length := Walk.not_nil_iff_lt_length.mp hrn
  have hlen : q.length+r.length = p.length := by
    rw [← hqr,Walk.length_append]
  have hu : p.getVert q.length = u := by
    rw [← hqr,Walk.getVert_append]
    simp only [lt_self_iff_false,ite_false,Nat.sub_self,Walk.getVert_zero]
  refine ⟨⟨q.length,by omega⟩,hql,?_,?_⟩
  · change q.length < p.length
    omega
  simpa only [Walk.getVert_zero,hu] using hau

def chordDart {a b : V} (p : H.Walk a b) (j : Fin (p.length+1))
    (hau : H.Adj (p.getVert 0) (p.getVert j.val)) : H.Dart :=
  ⟨(p.getVert 0,p.getVert j.val),hau⟩

/-- The explicit source makes the singleton's fibre definitionally the
pivot fibre, avoiding transports of actual residual walk endpoints. -/
def singletonDart {a b : V} (p : H.Walk a b) (j : Fin (p.length+1))
    (hj : 0 < j.val) : H.Dart :=
  ⟨(p.getVert j.val,p.getVert (j.val-1)),by
    have hprev : j.val-1 < p.length := by have := j.isLt; omega
    have hh := (p.adj_getVert_succ hprev).symm
    have hstep : j.val-1+1 = j.val := by omega
    simpa only [hstep] using hh⟩

omit [Fintype V] [DecidableEq V] [DecidableRel H.Adj] in
theorem singletonDart_eq_incoming {a b : V} (p : H.Walk a b)
    (j : Fin (p.length+1)) (hj : 0 < j.val) :
    singletonDart H p j hj = incoming H p j hj := by
  apply Dart.ext
  apply Prod.ext
  · exact (incoming_fst H p j hj).symm
  · rfl

omit [Fintype V] [DecidableRel H.Adj] in
theorem chord_ne_first_outgoing {a b : V} (p : H.Walk a b)
    (hp : p.IsHamiltonian) (j : Fin (p.length+1)) (hj : 2 ≤ j.val)
    (hau : H.Adj (p.getVert 0) (p.getVert j.val))
    (hlen : 0 < p.length) :
    chordDart H p j hau ≠ outgoing H p ⟨0,hlen⟩ := by
  intro he
  have hv := congrArg (fun x : H.Dart => x.snd) he
  change p.getVert j.val = p.getVert 1 at hv
  have hi := hp.isPath.getVert_injOn
    (show j.val ≤ p.length by have := j.isLt; omega)
    (show 1 ≤ p.length by omega) hv
  omega

omit [Fintype V] [DecidableRel H.Adj] in
theorem singleton_ne_chord_reverse {a b : V} (p : H.Walk a b)
    (hp : p.IsHamiltonian) (j : Fin (p.length+1)) (hj : 2 ≤ j.val)
    (hau : H.Adj (p.getVert 0) (p.getVert j.val)) :
    incoming H p j (by omega) ≠ (chordDart H p j hau).symm := by
  intro he
  have hv := congrArg (fun x : H.Dart => x.snd) he
  change p.getVert (j.val-1) = p.getVert 0 at hv
  have hi := hp.isPath.getVert_injOn
    (show j.val-1 ≤ p.length by have := j.isLt; omega) (Nat.zero_le _) hv
  omega

omit [Fintype V] [DecidableRel H.Adj] in
theorem chord_reverse_ne_pivot_outgoing {a b : V} (p : H.Walk a b)
    (hp : p.IsHamiltonian) (j : Fin (p.length+1))
    (hj : j.val < p.length)
    (hau : H.Adj (p.getVert 0) (p.getVert j.val)) :
    (chordDart H p j hau).symm ≠ outgoing H p ⟨j.val,hj⟩ := by
  intro he
  have hv := congrArg (fun x : H.Dart => x.snd) he
  change p.getVert 0 = p.getVert (j.val+1) at hv
  have hi := hp.isPath.getVert_injOn (Nat.zero_le _)
    (show j.val+1 ≤ p.length by omega) hv
  omega

end GillibertFairTraversal.HamiltonianChordIndex

#print axioms GillibertFairTraversal.HamiltonianChordIndex.exists_internal_chord_index
#print axioms GillibertFairTraversal.HamiltonianChordIndex.chord_ne_first_outgoing
#print axioms GillibertFairTraversal.HamiltonianChordIndex.singleton_ne_chord_reverse
#print axioms GillibertFairTraversal.HamiltonianChordIndex.chord_reverse_ne_pivot_outgoing
