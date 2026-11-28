import Mathlib

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Even cycles with the same ordered pair of incident edges have the same
opposite vertex. This is a hypothesis here, not an asserted graph theorem. -/
def EvenCyclePairRigid {V : Type*} (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ {v} (c d : G.Walk v v), c.IsCycle → d.IsCycle →
    c.length = 2*r → d.length = 2*r →
    c.getVert 1 = d.getVert 1 →
    c.getVert (c.length-1) = d.getVert (d.length-1) →
    c.getVert r = d.getVert r

theorem path_start_not_mem_support_tail {V : Type*} {G : SimpleGraph V}
    {u z : V} (p : G.Walk u z) (hp : p.IsPath) : u ∉ p.support.tail := by
  have heq : u :: p.support.tail = p.support := by cases p <;> rfl
  have hn : (u :: p.support.tail).Nodup := heq.symm ▸ hp.support_nodup
  exact (List.nodup_cons.mp hn).1

theorem isCycle_append_of_paths_meet_only_endpoints
    {V : Type*} {G : SimpleGraph V} {u z : V}
    (p : G.Walk u z) (q : G.Walk z u) (hp : p.IsPath) (hq : q.IsPath)
    (hmeet : ∀ w, w ∈ p.support → w ∈ q.support → w = u ∨ w = z)
    (hlong : 1 < p.length ∨ 1 < q.length) : (p.append q).IsCycle := by
  apply hp.isCycle_append hq _ hlong
  apply List.disjoint_left.mpr
  intro w hw hqw
  rcases hmeet w (List.mem_of_mem_tail hw) (List.mem_of_mem_tail hqw) with he | he
  · exact path_start_not_mem_support_tail p hp (he ▸ hw)
  · exact path_start_not_mem_support_tail q hq (he ▸ hqw)

theorem isCycle_one_step_shift {V : Type*} {G : SimpleGraph V}
    {u v : V} (h : G.Adj u v) (q : G.Walk v u)
    (hc : (Walk.cons h q).IsCycle) : (q.concat h).IsCycle := by
  classical
  have hr := hc.rotate (show v ∈ (Walk.cons h q).support by simp)
  simpa [Walk.rotate, Walk.dropUntil, Walk.takeUntil, h.ne,
    Walk.concat_eq_append] using hr

/-- Pairwise opposite-vertex rigidity excludes a theta made of three
equally long branches. Two cycles share one branch and have different
first vertices on their other branches, so shifting the shared branch
one step gives cycles through the same incident pair with distinct opposites. -/
theorem theta_impossible_of_even_cycle_pair_rigid
    {V : Type*} {G : SimpleGraph V} {u z : V} (r : ℕ) (hr : 2 ≤ r)
    (hR : EvenCyclePairRigid G r)
    (p : G.Walk u z) (q t : G.Walk z u)
    (hp : p.length = r) (hq : q.length = r) (ht : t.length = r)
    (hcq : (p.append q).IsCycle) (hct : (p.append t).IsCycle)
    (hne : q.getVert 1 ≠ t.getVert 1) : False := by
  classical
  cases p with
  | nil => simp at hp; omega
  | @cons u v z h p =>
    have hp' : p.length + 1 = r := by simpa using hp
    let c := (p.append q).concat h
    let d := (p.append t).concat h
    have hc : c.IsCycle := isCycle_one_step_shift h (p.append q) (by
      simpa only [Walk.cons_append] using hcq)
    have hd : d.IsCycle := isCycle_one_step_shift h (p.append t) (by
      simpa only [Walk.cons_append] using hct)
    have hcl : c.length = 2*r := by simp only [c,Walk.length_concat,Walk.length_append]; omega
    have hdl : d.length = 2*r := by simp only [d,Walk.length_concat,Walk.length_append]; omega
    have first (q : G.Walk z u) (hq : q.length = r) :
        ((p.append q).concat h).getVert 1 = p.getVert 1 := by
      rw [Walk.concat_eq_append,Walk.getVert_append',if_pos (by simp; omega),
        Walk.getVert_append',if_pos (by omega)]
    have hfirst : c.getVert 1 = d.getVert 1 := (first q hq).trans (first t ht).symm
    have hlast : c.getVert (c.length-1) = d.getVert (d.length-1) := by
      change c.penultimate = d.penultimate
      simp [c,d]
    have midpoint (q : G.Walk z u) (hq : q.length = r) :
        ((p.append q).concat h).getVert r = q.getVert 1 := by
      rw [Walk.concat_eq_append,Walk.getVert_append',if_pos (by simp; omega),
        Walk.getVert_append,if_neg (by omega)]
      congr 1
      omega
    have heq := hR c d hc hd hcl hdl hfirst hlast
    rw [show c.getVert r = q.getVert 1 from midpoint q hq,
      show d.getVert r = t.getVert 1 from midpoint t ht] at heq
    exact hne heq

#print axioms theta_impossible_of_even_cycle_pair_rigid
end GillibertGeodesicDeletion
