import ReflectedPrefixUncrossing
namespace GillibertGeodesicDeletion
open SimpleGraph

theorem minimum_bad_geodesics_cannot_leave_interior_without_return
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : ∀ x, G.degree x = 3)
    {u v w : V} (p : G.Walk u v) (hp : p.length = G.dist u v)
    (a : ℕ) (ha : 0 < a) (haL : a < p.length)
    (hmin : ∀ {x y} (r : G.Walk x y), r.length = G.dist x y → r.length < p.length →
      (G.induce {s | s ∉ r.support}).Connected)
    (hbadP : ¬ (G.induce {s | s ∉ p.support}).Connected)
    (q : G.Walk (p.getVert a) w) (hq : q.length = G.dist (p.getVert a) w)
    (hlen : q.length = p.length)
    (hout : ∀ j, 1 ≤ j → j ≤ q.length → q.getVert j ∉ p.support)
    (hbadQ : ¬ (G.induce {s | s ∉ q.support}).Connected) : False := by
  classical
  have hq1 := hout 1 (by omega) (by omega)
  obtain ⟨b,hb,hno⟩ : ∃ b, ∃ hb : b ∉ p.support,
      ¬ (G.induce {s | s ∉ p.support}).Reachable ⟨q.getVert 1,hq1⟩ ⟨b,hb⟩ := by
    by_contra hh
    push Not at hh
    apply hbadP
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    exact ⟨⟨q.getVert 1,hq1⟩,fun z => hh z.val z.property⟩
  let B := outsideReachSet G p b hb
  have hbB : b ∈ B := outsideReachSet_self G p b hb
  have hBT : B ⊆ {s | s ∉ q.support} := by
    intro s hs hm
    obtain ⟨j,hj,hjle⟩ := Walk.mem_support_iff_exists_getVert.mp hm
    by_cases hj0 : j = 0
    · exact hs.choose (by rw [← hj,hj0,Walk.getVert_zero]; exact p.getVert_mem_support a)
    have hreach := reachable_getVert_interval_in_induce q {s | s ∉ p.support} 1 j
      (by omega) hjle (fun k hk hkj => hout k hk (by omega))
    have hbs : (G.induce {s | s ∉ p.support}).Reachable ⟨b,hb⟩
        ⟨q.getVert j,hout j (by omega) hjle⟩ := by
      simpa only [hj] using hs.choose_spec
    exact hno (hreach.trans hbs.symm)
  have hPout : ∀ k, k ≤ p.length → k ≠ a → p.getVert k ∉ q.support := by
    intro k hk hka hm
    obtain ⟨j,hj,hjle⟩ := Walk.mem_support_iff_exists_getVert.mp hm
    by_cases hj0 : j = 0
    · have he : p.getVert a = p.getVert k := by simpa only [hj0,Walk.getVert_zero] using hj
      exact hka ((p.isPath_of_length_eq_dist hp).getVert_injOn (by omega : a ≤ p.length) hk he).symm
    · exact hout j (by omega) hjle (hj ▸ p.getVert_mem_support k)
  obtain ⟨e,he,hue,hbe⟩ := minimal_failed_deletion_component_touches_endpoint p hp
    (by omega) hmin hb
  have heB : e ∈ B := ⟨he,hbe⟩
  have hpr : p.reverse.length = G.dist v u := by simpa [SimpleGraph.dist_comm] using hp
  have hminR : ∀ {x y} (r : G.Walk x y), r.length = G.dist x y → r.length < p.reverse.length →
      (G.induce {s | s ∉ r.support}).Connected := by
    intro x y r hr hrl
    exact hmin r hr (by simpa using hrl)
  have hbR : b ∉ p.reverse.support := by simpa using hb
  obtain ⟨f,hfR,hvf,hbfR⟩ := minimal_failed_deletion_component_touches_endpoint p.reverse hpr
    (by simp; omega) hminR hbR
  have hf : f ∉ p.support := by simpa using hfR
  have hbf : (G.induce {s | s ∉ p.support}).Reachable ⟨b,hb⟩ ⟨f,hf⟩ := by
    let φ : (G.induce {s | s ∉ p.reverse.support}) →g (G.induce {s | s ∉ p.support}) :=
      { toFun := fun s => ⟨s.val,by intro hh; exact s.property (by simpa using hh)⟩,
        map_rel' := by intro x y h; exact h }
    exact hbfR.map φ
  have hfB : f ∈ B := ⟨hf,hbf⟩
  have hbeQ := outsideReachSet_reachable_in_induce_of_subset G p b hb {s | s ∉ q.support} hBT heB
  have hbfQ := outsideReachSet_reachable_in_induce_of_subset G p b hb {s | s ∉ q.support} hBT hfB
  have huQ : u ∉ q.support := by simpa only [Walk.getVert_zero] using hPout 0 (by omega) (by omega)
  have hvQ : v ∉ q.support := by simpa only [Walk.getVert_length] using hPout p.length (by omega) (by omega)
  have heQ : (G.induce {s | s ∉ q.support}).Adj ⟨u,huQ⟩ ⟨e,hBT heB⟩ := hue
  have hfQ : (G.induce {s | s ∉ q.support}).Adj ⟨v,hvQ⟩ ⟨f,hBT hfB⟩ := hvf
  have huvQ := heQ.reachable.trans (hbeQ.symm.trans (hbfQ.trans hfQ.reachable.symm))
  have hleft := reachable_getVert_interval_in_induce p {s | s ∉ q.support} 0 (a-1)
    (by omega) (by omega) (fun k hk hka => hPout k (by omega) (by omega))
  have hright := reachable_getVert_interval_in_induce p {s | s ∉ q.support} (a+1) p.length
    (by omega) (by omega) (fun k hak hk => hPout k hk (by omega))
  have hleft' : (G.induce {s | s ∉ q.support}).Reachable ⟨u,huQ⟩
      ⟨p.getVert (a-1),hPout (a-1) (by omega) (by omega)⟩ := by
    simpa only [Walk.getVert_zero] using hleft
  have hright' : (G.induce {s | s ∉ q.support}).Reachable
      ⟨p.getVert (a+1),hPout (a+1) (by omega) (by omega)⟩ ⟨v,hvQ⟩ := by
    simpa only [Walk.getVert_length] using hright
  have hreach := hleft'.symm.trans (huvQ.trans hright'.symm)
  have hminQ : ∀ {x y} (r : G.Walk x y), r.length = G.dist x y → r.length < q.length →
      (G.induce {s | s ∉ r.support}).Connected := by
    intro x y r hr hrl
    exact hmin r hr (by omega)
  have hprev : G.Adj (p.getVert a) (p.getVert (a-1)) := by
    have h := (p.adj_getVert_succ (by omega : a-1 < p.length)).symm
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ a)] using h
  have hne : p.getVert (a-1) ≠ p.getVert (a+1) := by
    intro heq
    have := (p.isPath_of_length_eq_dist hp).getVert_injOn
      (by omega : a-1 ≤ p.length) (by omega : a+1 ≤ p.length) heq
    omega
  exact minimal_failed_deletion_neighbours_not_reachable G q hq (by omega) (hreg _) hminQ hbadQ
    hprev (p.adj_getVert_succ haL) hne (hPout (a-1) (by omega) (by omega))
    (hPout (a+1) (by omega) (by omega)) hreach

#print axioms minimum_bad_geodesics_cannot_leave_interior_without_return
end GillibertGeodesicDeletion
