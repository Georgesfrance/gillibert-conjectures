import MixedCycleContact
import EvenPairTransport
import PairOrbitRigidity

namespace GillibertGeodesicDeletion
open SimpleGraph

private theorem oriented_mixed_source_antipode_of_no_bypass
    {V : Type*} (G F M : SimpleGraph V) (hdecomp : G = F ⊔ M)
    (h : ℕ)
    (hminimum : ∀ (u : V) (c : G.Walk u u), c.IsCycle →
      WalkUsesMatching M c → h ≤ c.length)
    (hFodd : ∀ (u : V) (c : F.Walk u u), c.IsCycle → Odd c.length)
    (r : ℕ) (heven : h=2*r)
    {u v s t : V} (p : G.Walk u v) (hp : p.length = G.dist u v)
    (_hus : G.Adj u s) (_hut : G.Adj u t) (hMs : M.Adj u s)
    (hsout : s ∉ p.support) (htout : t ∉ p.support)
    (hno : ¬ (G.induce {z | z ∉ p.support}).Reachable ⟨s,hsout⟩ ⟨t,htout⟩)
    (c : G.Walk u u) (hc : c.IsCycle) (hcl : c.length=2*r)
    (hfirst : c.getVert 1=s) (hlast : c.reverse.getVert 1=t) :
    c.getVert r = p.getVert r := by
  obtain ⟨a,b,hua,hub,q,hab,hceq⟩ := even_cycle_two_arc_decomposition c hc
  have hcf : c.getVert 1=a := by rw [hceq]; simp [Walk.concat_eq_append]
  have hcr : c.reverse.getVert 1=b := by
    rw [Walk.getVert_reverse]
    change c.penultimate=b
    rw [hceq]
    exact Walk.penultimate_concat (q.cons hua) hub.symm
  have has : a=s := hcf.symm.trans hfirst
  have hbt : b=t := hcr.symm.trans hlast
  have hMa : M.Adj u a := by simpa only [has] using hMs
  have hsouta : a ∉ p.support := by simpa only [has] using hsout
  have htoutb : b ∉ p.support := by simpa only [hbt] using htout
  have hnoab : ¬ (G.induce {z | z ∉ p.support}).Reachable ⟨a,hsouta⟩ ⟨b,htoutb⟩ := by
    intro hh
    apply hno
    simpa only [has,hbt] using hh
  have hcyc : ((q.cons hua).concat hub.symm).IsCycle := hceq ▸ hc
  have hlen : ((q.cons hua).concat hub.symm).length=h := by rw [← hceq]; exact hcl.trans heven.symm
  obtain ⟨r',hr',hhe,hrp,hanti,havoid⟩ := minimum_mixed_cycle_antipode_of_no_bypass
    G F M hdecomp h hminimum hFodd p hp hua hub hMa hsouta htoutb hnoab q hcyc hlen
  have hre : r'=r := by omega
  subst r'
  simpa only [← hceq] using hanti

/-- The fixed-antipode conclusion holds for either orientation of a
mixed source neighbour pair. Reversing the cycle preserves its antipode. -/
theorem mixed_cycle_source_antipode_of_no_bypass
    {V : Type*} (G F M : SimpleGraph V) (hdecomp : G = F ⊔ M)
    (h : ℕ)
    (hminimum : ∀ (u : V) (c : G.Walk u u), c.IsCycle →
      WalkUsesMatching M c → h ≤ c.length)
    (hFodd : ∀ (u : V) (c : F.Walk u u), c.IsCycle → Odd c.length)
    (r : ℕ) (heven : h=2*r)
    {u v s t : V} (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hus : G.Adj u s) (hut : G.Adj u t) (hMs : M.Adj u s)
    (hsout : s ∉ p.support) (htout : t ∉ p.support)
    (hno : ¬ (G.induce {z | z ∉ p.support}).Reachable ⟨s,hsout⟩ ⟨t,htout⟩)
    (c : G.Walk u u) (hc : c.IsCycle) (hcl : c.length=2*r)
    (hpair : (c.getVert 1=s ∧ c.reverse.getVert 1=t) ∨
      (c.getVert 1=t ∧ c.reverse.getVert 1=s)) :
    c.getVert r = p.getVert r := by
  rcases hpair with ⟨hf,hl⟩ | ⟨hf,hl⟩
  · exact oriented_mixed_source_antipode_of_no_bypass G F M hdecomp h hminimum hFodd
      r heven p hp hus hut hMs hsout htout hno c hc hcl hf hl
  · have hrlen : c.reverse.length=2*r := by simpa using hcl
    have hrev := oriented_mixed_source_antipode_of_no_bypass G F M hdecomp h hminimum hFodd
      r heven p hp hus hut hMs hsout htout hno c.reverse hc.reverse hrlen hl (by simpa using hf)
    have hmid : c.reverse.getVert r = c.getVert r := by
      rw [Walk.getVert_reverse,hcl]
      congr 1
      omega
    exact hmid.symm.trans hrev

/-- No-bypass rigidity transports only to the actual automorphism orbit
of the source MF pair; no global pair transitivity is asserted. -/
theorem mixed_cycle_pair_rigid_on_orbit_of_no_bypass
    {V : Type*} (G F M : SimpleGraph V) (hdecomp : G = F ⊔ M)
    (h : ℕ)
    (hminimum : ∀ (u : V) (c : G.Walk u u), c.IsCycle →
      WalkUsesMatching M c → h ≤ c.length)
    (hFodd : ∀ (u : V) (c : F.Walk u u), c.IsCycle → Odd c.length)
    (r : ℕ) (heven : h=2*r)
    {u v s t : V} (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hus : G.Adj u s) (hut : G.Adj u t) (hMs : M.Adj u s)
    (hsout : s ∉ p.support) (htout : t ∉ p.support)
    (hno : ¬ (G.induce {z | z ∉ p.support}).Reachable ⟨s,hsout⟩ ⟨t,htout⟩) :
    EvenCyclePairRigidOn G r (PairInAutomorphismOrbit G u s t) := by
  apply even_cycle_pair_rigid_on_orbit_of_source r u s t (p.getVert r)
  intro c hc hcl hpair
  exact mixed_cycle_source_antipode_of_no_bypass G F M hdecomp h hminimum hFodd
    r heven p hp hus hut hMs hsout htout hno c hc hcl hpair

#print axioms mixed_cycle_source_antipode_of_no_bypass
#print axioms mixed_cycle_pair_rigid_on_orbit_of_no_bypass
end GillibertGeodesicDeletion
