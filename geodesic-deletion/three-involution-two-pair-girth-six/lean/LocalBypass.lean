import CartesianScaffold

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- A single vertex can be removed from a connected induced graph whenever
all its surviving neighbours can reach one fixed survivor without that vertex. -/
theorem connected_induce_of_insert_bypass {V : Type*} (G : SimpleGraph V)
    (S : Set V) (x : V) (_hx : x ∉ S)
    (hc : (G.induce (insert x S)).Connected)
    (r : S)
    (hloc : ∀ y : S, G.Adj x y.val → (G.induce S).Reachable r y) :
    (G.induce S).Connected := by
  classical
  let f : ↑(insert x S : Set V) → ↑S := fun z =>
    if hz : z.val ∈ S then ⟨z.val,hz⟩ else r
  have edges {u v : (insert x S : Set V)}
      (huv : (G.induce (insert x S)).Adj u v) :
      (G.induce S).Reachable (f u) (f v) := by
    by_cases hu : u.val ∈ S <;> by_cases hv : v.val ∈ S
    · simp only [f,dif_pos hu,dif_pos hv]
      exact SimpleGraph.Adj.reachable huv
    · have hvx : v.val = x := (Set.mem_insert_iff.mp v.property).resolve_right hv
      simp only [f,dif_pos hu,dif_neg hv]
      apply (hloc ⟨u.val,hu⟩ ?_).symm
      simpa [hvx] using huv.symm
    · have hux : u.val = x := (Set.mem_insert_iff.mp u.property).resolve_right hu
      simp only [f,dif_neg hu,dif_pos hv]
      apply hloc ⟨v.val,hv⟩
      simpa [hux] using huv
    · have hux : u.val = x := (Set.mem_insert_iff.mp u.property).resolve_right hu
      have hvx : v.val = x := (Set.mem_insert_iff.mp v.property).resolve_right hv
      change G.Adj u.val v.val at huv
      simp [hux,hvx] at huv
  have lift {u v : (insert x S : Set V)} (p : (G.induce (insert x S)).Walk u v) :
      (G.induce S).Reachable (f u) (f v) := by
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons h p ih => exact (edges h).trans ih
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨r,?_⟩
  intro z
  obtain ⟨p⟩ := hc.preconnected ⟨r.val,Set.mem_insert_of_mem x r.property⟩
    ⟨z.val,Set.mem_insert_of_mem x z.property⟩
  simpa only [f,dif_pos r.property,dif_pos z.property] using lift p

#print axioms connected_induce_of_insert_bypass

/-- A local condition sufficient for all shortest-walk deletions. -/
def HasLocalGeodesicBypass {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ {u v : V} (p : G.Walk u v), p.length = G.dist u v →
    ∃ r : {z | z ∉ p.support},
      ∀ y : {z | z ∉ p.support}, G.Adj u y.val →
        (G.induce {z | z ∉ p.support}).Reachable r y

/-- Induction on the shortest walk turns local neighbour bypasses into the
full single-graph deletion property. -/
theorem hasGeodesicDeletion_of_local_bypass {V : Type*} (G : SimpleGraph V)
    (hG : G.Connected) (hloc : HasLocalGeodesicBypass G) : HasGeodesicDeletion G := by
  classical
  have all : ∀ {u v : V} (p : G.Walk u v), p.length = G.dist u v →
      (G.induce {z | z ∉ p.support}).Connected := by
    intro u v p
    induction p with
    | @nil u =>
      intro hp
      obtain ⟨r,hr⟩ := hloc (Walk.nil : G.Walk u u) hp
      apply connected_induce_of_insert_bypass G {z | z ∉ (Walk.nil : G.Walk u u).support} u
        (by simp) ?_ r hr
      let f : G →g G.induce (insert u {z | z ∉ (Walk.nil : G.Walk u u).support}) :=
        { toFun := fun z => ⟨z,by by_cases hz : z = u <;> simp [hz]⟩
          map_rel' := by intro x y hxy; exact hxy }
      apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
      refine ⟨f u,?_⟩
      intro z
      exact (hG.preconnected u z.val).map f
    | @cons u w v h q ih =>
      intro hp
      have hq := SimpleGraph.length_eq_dist_of_subwalk hp (q.isSubwalk_cons h)
      have hc := ih hq
      have hu : u ∉ q.support :=
        ((Walk.cons_isPath_iff h q).mp ((q.cons h).isPath_of_length_eq_dist hp)).2
      have he : insert u {z | z ∉ (q.cons h).support} = {z | z ∉ q.support} := by
        ext z
        simp only [Set.mem_insert_iff,Set.mem_ofPred_eq,Walk.support_cons,List.mem_cons,not_or]
        constructor
        · rintro (rfl | ⟨_,hz⟩)
          · exact hu
          · exact hz
        · intro hz
          by_cases hzu : z = u
          · exact Or.inl hzu
          · exact Or.inr ⟨hzu,hz⟩
      obtain ⟨r,hr⟩ := hloc (q.cons h) hp
      apply connected_induce_of_insert_bypass G {z | z ∉ (q.cons h).support} u
        (by simp) ?_ r hr
      rw [he]
      exact hc
  intro u v p _ hp
  exact all p hp

#print axioms hasGeodesicDeletion_of_local_bypass
end GillibertGeodesicDeletion
