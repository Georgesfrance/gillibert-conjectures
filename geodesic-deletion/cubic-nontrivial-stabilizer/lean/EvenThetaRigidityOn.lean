import EvenThetaRigidity

namespace GillibertGeodesicDeletion
open SimpleGraph

def EvenCyclePairRigidOn {V : Type*} (G : SimpleGraph V) (r : ℕ)
    (P : V → V → V → Prop) : Prop :=
  ∀ {v} (c d : G.Walk v v), c.IsCycle → d.IsCycle →
    c.length = 2*r → d.length = 2*r →
    P v (c.getVert 1) (c.getVert (c.length-1)) →
    c.getVert 1 = d.getVert 1 →
    c.getVert (c.length-1) = d.getVert (d.length-1) →
    c.getVert r = d.getVert r

theorem isCycle_append_comm {V : Type*} {G : SimpleGraph V} {u v : V}
    (a : G.Walk u v) (b : G.Walk v u) :
    (a.append b).IsCycle ↔ (b.append a).IsCycle := by
  have hnil : (a.append b = Walk.nil) ↔ (b.append a = Walk.nil) := by
    rw [Walk.eq_nil_iff_nil, Walk.eq_nil_iff_nil,
      Walk.nil_append_iff, Walk.nil_append_iff, and_comm]
  simp only [Walk.isCycle_def, Walk.isTrail_def, Walk.edges_append,
    List.nodup_append, Walk.tail_support_append]
  constructor <;> rintro ⟨⟨ha,hb,hab⟩,hne,ha',hb',hab'⟩
  · exact ⟨⟨hb,ha,fun x hx y hy => (hab y hy x hx).symm⟩,
      fun h => hne (hnil.mpr h),hb',ha',fun x hx y hy => (hab' y hy x hx).symm⟩
  · exact ⟨⟨hb,ha,fun x hx y hy => (hab y hy x hx).symm⟩,
      fun h => hne (hnil.mp h),hb',ha',fun x hx y hy => (hab' y hy x hx).symm⟩

theorem theta_impossible_of_even_cycle_pair_rigid_on
    {V : Type*} {G : SimpleGraph V} {u z : V}
    (r i : ℕ) (hi : 0 < i) (hir : i < r)
    (P : V → V → V → Prop) (hR : EvenCyclePairRigidOn G r P)
    (p : G.Walk u z) (q t : G.Walk z u)
    (hp : p.length = r) (hq : q.length = r) (ht : t.length = r)
    (hcq : (p.append q).IsCycle) (hct : (p.append t).IsCycle)
    (hP : P (p.getVert i) (p.getVert (i+1)) (p.getVert (i-1)))
    (hne : q.getVert i ≠ t.getVert i) : False := by
  classical
  let a := p.take i
  let b := p.drop i
  have hal : a.length = i := by simp [a,Walk.take_length,hp,Nat.min_eq_left (by omega : i ≤ r)]
  have hbl : b.length = r-i := by simp [b,Walk.drop_length,hp]
  let c := (b.append q).append a
  let d := (b.append t).append a
  have hc : c.IsCycle := by
    apply (isCycle_append_comm a (b.append q)).mp
    change ((p.take i).append ((p.drop i).append q)).IsCycle
    rw [Walk.append_assoc,Walk.append_take_drop_eq]
    exact hcq
  have hd : d.IsCycle := by
    apply (isCycle_append_comm a (b.append t)).mp
    change ((p.take i).append ((p.drop i).append t)).IsCycle
    rw [Walk.append_assoc,Walk.append_take_drop_eq]
    exact hct
  have len (q : G.Walk z u) (hql : q.length = r) :
      ((b.append q).append a).length = 2*r := by
    simp only [Walk.length_append,hal,hbl,hql]
    omega
  have first (q : G.Walk z u) (hql : q.length = r) :
      ((b.append q).append a).getVert 1 = p.getVert (i+1) := by
    rw [Walk.getVert_append',if_pos (by simp only [Walk.length_append,hbl,hql]; omega),
      Walk.getVert_append',if_pos (by omega)]
    simp only [b,Walk.drop_getVert]
  have last (q : G.Walk z u) (hql : q.length = r) :
      ((b.append q).append a).getVert (((b.append q).append a).length-1) =
        p.getVert (i-1) := by
    rw [Walk.getVert_append,if_neg (by simp only [Walk.length_append,hal,hbl,hql]; omega)]
    change (p.take i).getVert _ = _
    rw [Walk.take_getVert]
    congr 1
    simp only [Walk.length_append,hal,hbl,hql]
    omega
  have mid (q : G.Walk z u) (hql : q.length = r) :
      ((b.append q).append a).getVert r = q.getVert i := by
    rw [Walk.getVert_append',if_pos (by simp only [Walk.length_append,hbl,hql]; omega),
      Walk.getVert_append,if_neg (by omega)]
    congr 1
    omega
  have hpC : P (p.getVert i) (c.getVert 1) (c.getVert (c.length-1)) := by
    rw [show c.getVert 1 = p.getVert (i+1) from first q hq,
      show c.getVert (c.length-1) = p.getVert (i-1) from last q hq]
    exact hP
  have heq := hR c d hc hd (len q hq) (len t ht) hpC
    ((first q hq).trans (first t ht).symm) ((last q hq).trans (last t ht).symm)
  rw [show c.getVert r = q.getVert i from mid q hq,
    show d.getVert r = t.getVert i from mid t ht] at heq
  exact hne heq

#print axioms theta_impossible_of_even_cycle_pair_rigid_on
#print axioms isCycle_append_comm
end GillibertGeodesicDeletion
