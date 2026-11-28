import InternalHamiltonianPivot
import TruncationHighVisitOrder

/-!
Verified: the HIGH traversal is a genuine base walk, obtained from
the actual internal chord split. Its only repeated vertex is the pivot;
its edges are not repeated. This file supplies geometric construction
data, not an extra hypothesis for the eventual arc-transitive theorem.
-/

namespace GillibertFairTraversal.TruncationHighBaseGeometry

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj]

def highWalk {a u b : V} (q : H.Walk a u) (r : H.Walk u b)
    (hau : H.Adj a u) : H.Walk u b :=
  q.reverse.append (Walk.cons hau r)

omit [Fintype V] [DecidableEq V] [DecidableRel H.Adj] in
/-- Chord insertion adds one actual external transition. -/
theorem highWalk_length {a u b : V} (q : H.Walk a u) (r : H.Walk u b)
    (hau : H.Adj a u) :
    (highWalk H q r hau).length = (q.append r).length + 1 := by
  simp only [highWalk, Walk.length_append, Walk.length_reverse, Walk.length_cons]
  omega

omit [Fintype V] [DecidableEq V] [DecidableRel H.Adj] in
/-- The pivot is the initial singleton visit and the later residual visit.
The other base vertices occur in exactly their Hamiltonian order. -/
theorem highWalk_support {a u b : V} (q : H.Walk a u) (r : H.Walk u b)
    (hau : H.Adj a u) (A R : List V)
    (hq : q.support = A ++ [u]) (hr : r.support = u :: R) :
    (highWalk H q r hau).support = u :: (A.reverse ++ u :: R) := by
  simp only [highWalk, Walk.support_append, Walk.support_cons, List.tail_cons,
    Walk.support_reverse, hq, hr, List.reverse_append, List.reverse_singleton]
  simp only [List.cons_append, List.nil_append]

omit [Fintype V] [DecidableEq V] [DecidableRel H.Adj] in
/-- A true split of a Hamiltonian path cannot contain the inserted chord
already. In particular, no entry/exit port of the HIGH traversal backtracks.
This is proved from actual walk edge disjointness, not degree counting. -/
theorem highWalk_isTrail {a u b : V} (q : H.Walk a u) (r : H.Walk u b)
    (hau : H.Adj a u) (hp : (q.append r).IsPath)
    (hpa : q.penultimate ≠ a) :
    (highWalk H q r hau).IsTrail := by
  have hqp : q.IsPath := hp.of_append_left
  have hrp : r.IsPath := hp.of_append_right
  have htr := (Walk.isTrail_append q r).mp hp.isTrail
  have hnotq : s(a,u) ∉ q.edges := by
    intro he
    have he' : s(u,a) ∈ q.edges := by rwa [Sym2.eq_swap]
    exact hpa (hqp.eq_penultimate_of_mem_edges he').symm
  have hnotr : s(a,u) ∉ r.edges := by
    intro he
    have ha : a ∈ r.support := r.fst_mem_support_of_mem_edges he
    rw [← r.cons_tail_support] at ha
    rcases List.mem_cons.mp ha with heq | ha
    · exact H.ne_of_adj hau heq
    · have hn := hp.support_nodup
      rw [Walk.support_append] at hn
      have hd := (List.nodup_append.mp hn).2.2
      exact hd a q.start_mem_support a ha rfl
  apply (Walk.isTrail_append _ _).mpr
  refine ⟨hqp.isTrail.reverse q, (Walk.isTrail_cons hau r).mpr ⟨hrp.isTrail,hnotr⟩, ?_⟩
  intro e heq her
  have heq' : e ∈ q.edges := by simpa only [Walk.edges_reverse, List.mem_reverse] using heq
  rw [Walk.edges_cons, List.mem_cons] at her
  rcases her with he | her
  · exact hnotq (he ▸ heq')
  · exact htr.2.2 heq' her

/-- All HIGH visit geometry is obtained from the original HP and degree
at its first vertex. The chord, split, three distinct ports, base cover,
and non-backtracking traversal are conclusions rather than inputs. -/
theorem exists_high_base_geometry {a b : V} (p : H.Walk a b)
    (hp : p.IsHamiltonian) (hdeg : 4 ≤ H.degree a) :
    ∃ u : V, ∃ q : H.Walk a u, ∃ r : H.Walk u b,
      ∃ hau : H.Adj a u, ∃ A R : List V,
        q.append r = p ∧ 2 ≤ q.length ∧ ¬ r.Nil ∧
        q.penultimate ≠ a ∧ r.snd ≠ a ∧ q.penultimate ≠ r.snd ∧
        q.support = A ++ [u] ∧ r.support = u :: R ∧
        p.support = A ++ u :: R ∧
        (A ++ u :: R).Nodup ∧ (∀ v, v ∈ A ++ u :: R) ∧
        (highWalk H q r hau).support = u :: (A.reverse ++ u :: R) ∧
        (highWalk H q r hau).IsTrail := by
  obtain ⟨u,q,r,hau,hqr,hql,hrn,hpa,hra,hpr⟩ :=
    exists_internal_hamiltonian_pivot H p hp hdeg
  have hqn : ¬ q.Nil := by
    intro hn
    have hz := Walk.length_eq_zero_iff.mpr hn
    omega
  let A := q.dropLast.support
  let R := r.support.tail
  have hq : q.support = A ++ [u] := by
    have hc := q.concat_dropLast (q.adj_penultimate hqn)
    have hs := congrArg (fun t : H.Walk a u => t.support) hc
    simpa only [Walk.support_concat] using hs.symm
  have hr : r.support = u :: R := r.cons_tail_support.symm
  have hs : p.support = A ++ u :: R := by
    rw [← hqr, Walk.support_append, hq]
    change (A ++ [u]) ++ R = A ++ u :: R
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hpqr : (q.append r).IsPath := by rw [hqr]; exact hp.isPath
  refine ⟨u,q,r,hau,A,R,hqr,hql,hrn,hpa,hra,hpr,hq,hr,hs,?_,?_,?_,?_⟩
  · exact hs ▸ hp.isPath.support_nodup
  · intro v
    exact hs ▸ hp.mem_support v
  · exact highWalk_support H q r hau A R hq hr
  · exact highWalk_isTrail H q r hau hpqr hpa

end GillibertFairTraversal.TruncationHighBaseGeometry

#print axioms GillibertFairTraversal.TruncationHighBaseGeometry.highWalk_isTrail
#print axioms GillibertFairTraversal.TruncationHighBaseGeometry.exists_high_base_geometry
