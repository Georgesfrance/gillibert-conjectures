import ThetaSelectedGraph

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Even without an orientation, every cubic theta contains an internal
selected MF pair. This supplies the complete-dart-orbit branch. -/
theorem theta_supplies_internal_matching_pair
    {V : Type*} [Fintype V] [DecidableEq V]
    (G F M : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel M.Adj]
    (hdecomp : G = F ⊔ M)
    (hreg : ∀ x, G.degree x=3) (hMdeg : ∀ x, M.degree x=1)
    {u z : V} (r : ℕ) (hr : 2 ≤ r) (a b c : G.Walk u z)
    (ha : a.length=r) (hb : b.length=r) (hc : c.length=r)
    (hab : (a.append b.reverse).IsCycle)
    (hac : (a.append c.reverse).IsCycle)
    (hbc : (b.append c.reverse).IsCycle) :
    ∃ x m f, x ≠ u ∧ x ≠ z ∧
      (thetaSpanningGraph a b c).Adj x m ∧
      (thetaSpanningGraph a b c).Adj x f ∧ m ≠ f ∧ M.Adj x m ∧ F.Adj x f := by
  classical
  let H := thetaSpanningGraph a b c
  have hHG : H ≤ G := thetaSpanningGraph_le a b c
  have hMG : M ≤ G := by intro x y hxy; rw [hdecomp]; exact Or.inr hxy
  have hNu : H.neighborSet u = G.neighborSet u :=
    thetaSpanningGraph_neighborSet_start_eq_ambient r hr a b c ha hb hc hab hac hbc (hreg u)
  obtain ⟨m,hum,_⟩ := degree_eq_one_iff_existsUnique_adj.mp (hMdeg u)
  have hHum : H.Adj u m := by
    change m ∈ H.neighborSet u
    rw [hNu]
    exact hMG hum
  have hmu : m ≠ u := hum.ne.symm
  have hmz : m ≠ z := by
    intro he
    apply thetaSpanningGraph_not_adj_roots r hr a b c ha hb hc hab hac
    simpa only [H,he] using hHum
  obtain ⟨s,t,hst,hN⟩ := thetaSpanningGraph_nonroot_neighborSet_pair
    r hr a b c ha hb hc hab hac hbc m u hmu hmz hHum.symm
  change H.neighborSet m={s,t} at hN
  have huN : u=s ∨ u=t := by
    have hh : u ∈ H.neighborSet m := hHum.symm
    simpa only [hN,Set.mem_insert_iff,Set.mem_singleton_iff] using hh
  have finish (f : V) (hN' : H.neighborSet m={u,f}) (huf : u ≠ f) :
      H.Adj m f ∧ F.Adj m f := by
    have hHf : H.Adj m f := by
      change f ∈ H.neighborSet m
      rw [hN']
      simp
    refine ⟨hHf,?_⟩
    have hg := hHG hHf
    rw [hdecomp] at hg
    rcases hg with hF | hM
    · exact hF
    · obtain ⟨n,hmn,hun⟩ := degree_eq_one_iff_existsUnique_adj.mp (hMdeg m)
      have he : f=u := (hun f hM).trans (hun u hum.symm).symm
      exact False.elim (huf he.symm)
  rcases huN with he | he
  · have huf : u ≠ t := by simpa only [he] using hst
    obtain ⟨hHf,hF⟩ := finish t (by simpa only [he] using hN) huf
    exact ⟨m,u,t,hmu,hmz,hHum.symm,hHf,huf,hum.symm,hF⟩
  · have huf : u ≠ s := by simpa only [he] using hst.symm
    obtain ⟨hHf,hF⟩ := finish s (by simpa only [he,Set.pair_comm] using hN) huf
    exact ⟨m,u,s,hmu,hmz,hHum.symm,hHf,huf,hum.symm,hF⟩

#print axioms theta_supplies_internal_matching_pair
end GillibertGeodesicDeletion
