import EvenFactorNoBypassContact
import EvenPairTransport
import PairOrbitRigidity

namespace GillibertGeodesicDeletion
open SimpleGraph

private theorem oriented_even_factor_source_antipode_of_no_bypass
    {V : Type*} (G F M : SimpleGraph V) (hdecomp : G = F ⊔ M)
    (h : ℕ)
    (hminimum : ∀ (u : V) (c : G.Walk u u), c.IsCycle →
      WalkUsesMatching M c → h ≤ c.length)
    (g : ℕ) (hFmin : ∀ (u : V) (c : F.Walk u u), c.IsCycle → c.length=g)
    (r : ℕ) (heven : h=2*r)
    {u v s t : V} (p : G.Walk u v) (hp : p.length = G.dist u v)
    (_hus : G.Adj u s) (_hut : G.Adj u t) (hMs : M.Adj u s)
    (hsout : s ∉ p.support) (htout : t ∉ p.support)
    (hno : ¬ (G.induce {z | z ∉ p.support}).Reachable ⟨s,hsout⟩ ⟨t,htout⟩)
    (hNoHalf : ¬ HasHalfFactorPrefix F p g)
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
  have hEither := even_factor_no_bypass_antipode_or_half_prefix
    G F M hdecomp h hminimum g hFmin p hp hua hub hMa hsouta htoutb hnoab q hcyc hlen
  rcases hEither with ⟨r',hr',hhe,hrp,hanti,havoid⟩ | hhalf
  · have hre : r'=r := by omega
    subst r'
    simpa only [← hceq] using hanti
  · exact False.elim (hNoHalf hhalf)
/-- The fixed-antipode conclusion holds for either orientation of a
mixed source neighbour pair. Reversing the cycle preserves its antipode. -/
theorem even_factor_cycle_source_antipode_of_no_half_prefix
    {V : Type*} (G F M : SimpleGraph V) (hdecomp : G = F ⊔ M)
    (h : ℕ)
    (hminimum : ∀ (u : V) (c : G.Walk u u), c.IsCycle →
      WalkUsesMatching M c → h ≤ c.length)
    (g : ℕ) (hFmin : ∀ (u : V) (c : F.Walk u u), c.IsCycle → c.length=g)
    (r : ℕ) (heven : h=2*r)
    {u v s t : V} (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hus : G.Adj u s) (hut : G.Adj u t) (hMs : M.Adj u s)
    (hsout : s ∉ p.support) (htout : t ∉ p.support)
    (hno : ¬ (G.induce {z | z ∉ p.support}).Reachable ⟨s,hsout⟩ ⟨t,htout⟩)
    (hNoHalf : ¬ HasHalfFactorPrefix F p g)
    (c : G.Walk u u) (hc : c.IsCycle) (hcl : c.length=2*r)
    (hpair : (c.getVert 1=s ∧ c.reverse.getVert 1=t) ∨
      (c.getVert 1=t ∧ c.reverse.getVert 1=s)) :
    c.getVert r = p.getVert r := by
  rcases hpair with ⟨hf,hl⟩ | ⟨hf,hl⟩
  · exact oriented_even_factor_source_antipode_of_no_bypass G F M hdecomp h hminimum g hFmin
      r heven p hp hus hut hMs hsout htout hno hNoHalf c hc hcl hf hl
  · have hrlen : c.reverse.length=2*r := by simpa using hcl
    have hrev := oriented_even_factor_source_antipode_of_no_bypass G F M hdecomp h hminimum g hFmin
      r heven p hp hus hut hMs hsout htout hno hNoHalf c.reverse hc.reverse hrlen hl (by simpa using hf)
    have hmid : c.reverse.getVert r = c.getVert r := by
      rw [Walk.getVert_reverse,hcl]
      congr 1
      omega
    exact hmid.symm.trans hrev

/-- No-bypass rigidity transports only to the actual automorphism orbit
of the source MF pair; no global pair transitivity is asserted. -/
theorem even_factor_pair_rigid_on_orbit_of_no_half_prefix
    {V : Type*} (G F M : SimpleGraph V) (hdecomp : G = F ⊔ M)
    (h : ℕ)
    (hminimum : ∀ (u : V) (c : G.Walk u u), c.IsCycle →
      WalkUsesMatching M c → h ≤ c.length)
    (g : ℕ) (hFmin : ∀ (u : V) (c : F.Walk u u), c.IsCycle → c.length=g)
    (r : ℕ) (heven : h=2*r)
    {u v s t : V} (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hus : G.Adj u s) (hut : G.Adj u t) (hMs : M.Adj u s)
    (hsout : s ∉ p.support) (htout : t ∉ p.support)
    (hno : ¬ (G.induce {z | z ∉ p.support}).Reachable ⟨s,hsout⟩ ⟨t,htout⟩)
    (hNoHalf : ¬ HasHalfFactorPrefix F p g) :
    EvenCyclePairRigidOn G r (PairInAutomorphismOrbit G u s t) := by
  apply even_cycle_pair_rigid_on_orbit_of_source r u s t (p.getVert r)
  intro c hc hcl hpair
  exact even_factor_cycle_source_antipode_of_no_half_prefix G F M hdecomp h hminimum g hFmin
    r heven p hp hus hut hMs hsout htout hno hNoHalf c hc hcl hpair

#print axioms even_factor_cycle_source_antipode_of_no_half_prefix
#print axioms even_factor_pair_rigid_on_orbit_of_no_half_prefix
end GillibertGeodesicDeletion
