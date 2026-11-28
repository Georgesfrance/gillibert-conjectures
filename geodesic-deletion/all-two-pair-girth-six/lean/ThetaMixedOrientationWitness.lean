import ThetaSelectedGraph
import SelectedMixedBoundary

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- Every equal-arm theta in a cubic matching/2factor decomposition has
both internal orientation types. The geometric proof explicitly supplies
one selected matching vertex and checks that both roots balance. -/
theorem theta_supplies_both_internal_orientation_types
    {V : Type*} [Fintype V] [DecidableEq V]
    (G F M : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel M.Adj]
    (hdecomp : G = F ⊔ M)
    (hdis : ∀ x y, M.Adj x y → ¬ F.Adj x y)
    (hreg : ∀ x, G.degree x=3) (hMdeg : ∀ x, M.degree x=1)
    (σ : Equiv.Perm V)
    (horient : ∀ x y, F.Adj x y ↔ y=σ x ∨ y=σ.symm x)
    (hne : ∀ x, σ x ≠ σ.symm x)
    {u z : V} (r : ℕ) (hr : 2 ≤ r) (a b c : G.Walk u z)
    (ha : a.length=r) (hb : b.length=r) (hc : c.length=r)
    (hab : (a.append b.reverse).IsCycle)
    (hac : (a.append c.reverse).IsCycle)
    (hbc : (b.append c.reverse).IsCycle) :
    (∃ x, x ∉ ({u,z} : Set V) ∧
      (thetaSpanningGraph a b c).Adj x (σ x) ∧
      ¬ (thetaSpanningGraph a b c).Adj x (σ.symm x)) ∧
    (∃ x, x ∉ ({u,z} : Set V) ∧
      (thetaSpanningGraph a b c).Adj x (σ.symm x) ∧
      ¬ (thetaSpanningGraph a b c).Adj x (σ x)) := by
  classical
  let H := thetaSpanningGraph a b c
  have hHG : H ≤ G := thetaSpanningGraph_le a b c
  have hFG : F ≤ G := by intro x y hxy; rw [hdecomp]; exact Or.inl hxy
  have hMG : M ≤ G := by intro x y hxy; rw [hdecomp]; exact Or.inr hxy
  have hdec : ∀ x y, G.Adj x y → F.Adj x y ∨ M.Adj x y := by
    intro x y hxy
    rw [hdecomp] at hxy
    exact hxy
  have hunique : ∀ x y w, M.Adj x y → M.Adj x w → y=w := by
    intro x y w hxy hxw
    obtain ⟨m,hxm,hm⟩ := degree_eq_one_iff_existsUnique_adj.mp (hMdeg x)
    exact (hm y hxy).trans (hm w hxw).symm
  have hNu : H.neighborSet u = G.neighborSet u :=
    thetaSpanningGraph_neighborSet_start_eq_ambient r hr a b c ha hb hc hab hac hbc (hreg u)
  have hNz : H.neighborSet z = G.neighborSet z :=
    thetaSpanningGraph_neighborSet_end_eq_ambient r hr a b c ha hb hc hab hac hbc (hreg z)
  have hroots : ∀ x ∈ ({u,z} : Set V), H.Adj x (σ x) ↔ H.Adj x (σ.symm x) := by
    intro x hx
    have hfull : H.neighborSet x=G.neighborSet x := by
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
      exact hx.elim (fun he => he ▸ hNu) (fun he => he ▸ hNz)
    have hout : H.Adj x (σ x) := by
      change σ x ∈ H.neighborSet x
      rw [hfull]
      exact hFG ((horient x (σ x)).mpr (Or.inl rfl))
    have hin : H.Adj x (σ.symm x) := by
      change σ.symm x ∈ H.neighborSet x
      rw [hfull]
      exact hFG ((horient x (σ.symm x)).mpr (Or.inr rfl))
    exact ⟨fun _ => hin,fun _ => hout⟩
  obtain ⟨m,hum,_⟩ := degree_eq_one_iff_existsUnique_adj.mp (hMdeg u)
  have hHum : H.Adj u m := by
    change m ∈ H.neighborSet u
    rw [hNu]
    exact hMG hum
  have hmu : m ≠ u := hum.ne.symm
  have hmz : m ≠ z := by
    intro he
    have hno := thetaSpanningGraph_not_adj_roots r hr a b c ha hb hc hab hac
    apply hno
    simpa only [H,he] using hHum
  have hpair : ∃ s t, s ≠ t ∧ H.neighborSet m={s,t} :=
    thetaSpanningGraph_nonroot_neighborSet_pair r hr a b c ha hb hc hab hac hbc m u hmu hmz hHum.symm
  exact selected_matching_vertex_supplies_both_internal_types G F M H σ {u,z}
    hHG hdec hdis horient hunique hne hroots m u hum.symm hHum.symm hpair

#print axioms theta_supplies_both_internal_orientation_types
end GillibertGeodesicDeletion
