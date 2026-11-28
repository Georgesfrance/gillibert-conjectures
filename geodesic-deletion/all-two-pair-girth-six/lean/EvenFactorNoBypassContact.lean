import EvenFactorMixedContact

namespace GillibertGeodesicDeletion
open SimpleGraph

/-- A geodesic begins with exactly half of a factor cycle's length,
using only factor edges throughout that prefix. -/
def HasHalfFactorPrefix {V : Type*} {G : SimpleGraph V} (F : SimpleGraph V)
    {u v : V} (p : G.Walk u v) (g : ℕ) : Prop :=
  ∃ i, 2 ≤ i ∧ g=2*i ∧ i ≤ p.length ∧ ∀ e ∈ (p.take i).edges, e ∈ F.edgeSet
theorem even_factor_no_bypass_antipode_or_half_prefix
    {V : Type*} (G F M : SimpleGraph V) (hdecomp : G = F ⊔ M)
    (h : ℕ)
    (hminimum : ∀ (u : V) (c : G.Walk u u), c.IsCycle →
      WalkUsesMatching M c → h ≤ c.length)
    (g : ℕ) (hFmin : ∀ (u : V) (c : F.Walk u u), c.IsCycle → c.length=g)
    {u v s t : V} (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hus : G.Adj u s) (hut : G.Adj u t) (hMs : M.Adj u s)
    (hsout : s ∉ p.support) (htout : t ∉ p.support)
    (hno : ¬ (G.induce {z | z ∉ p.support}).Reachable ⟨s,hsout⟩ ⟨t,htout⟩)
    (q : G.Walk s t) (hc : ((q.cons hus).concat hut.symm).IsCycle)
    (hlen : ((q.cons hus).concat hut.symm).length = h) :
    (∃ r, 2 ≤ r ∧ h = 2*r ∧ r ≤ p.length ∧
      ((q.cons hus).concat hut.symm).getVert r = p.getVert r ∧
      ∀ j, 0 < j → j < r → p.getVert j ∉ ((q.cons hus).concat hut.symm).support) ∨
      HasHalfFactorPrefix F p g := by
  classical
  let c := (q.cons hus).concat hut.symm
  have htail : (q.concat hut.symm).IsPath := by
    simpa [c,Walk.concat_cons] using hc.isPath_tail
  have huq : u ∉ q.support := (Walk.concat_isPath_iff hut.symm).mp htail |>.2
  have hsub : q.IsSubwalk c := (q.isSubwalk_cons hus).concat hut.symm
  have hmeet : ∃ w, w ∈ q.support ∧ w ∈ p.support := by
    by_contra hh
    apply hno
    constructor
    exact q.induce {z | z ∉ p.support} (by intro z hz hpz; exact hh ⟨z,hz,hpz⟩)
  obtain ⟨w,hwq,hwp⟩ := hmeet
  obtain ⟨k,hk,hkle⟩ := Walk.mem_support_iff_exists_getVert.mp hwp
  have hkpos : 1 ≤ k := by
    by_contra hh
    have hk0 : k=0 := by omega
    have hwu : w=u := by simpa [hk0] using hk.symm
    exact huq (hwu ▸ hwq)
  have hex : ∃ i, 1 ≤ i ∧ i ≤ p.length ∧ p.getVert i ∈ c.support :=
    ⟨k,hkpos,hkle,hk ▸ hsub.support_subset hwq⟩
  let i := Nat.find hex
  have hi := Nat.find_spec hex
  have himin (j : ℕ) (hj : 0 < j) (hji : j < i) : p.getVert j ∉ c.support := by
    intro hjmem
    have hle := Nat.find_min' hex ⟨hj,by omega,hjmem⟩
    change i ≤ j at hle
    omega
  have hfirstM : M.Adj u (c.getVert 1) := by simpa [c,Walk.concat_cons] using hMs
  have hfirst : p.getVert 1 ∉ c.support := by
    intro hmem
    have hplen : 0 < p.length := by omega
    have hadj : G.Adj u (p.getVert 1) := by simpa using p.adj_getVert_succ hplen
    have hports := neighbour_on_minimum_mixed_cycle M h hminimum c hc hlen hfirstM hadj hmem
    have hcs : c.getVert 1=s := by simp [c,Walk.concat_cons]
    have hct : c.reverse.getVert 1=t := by simp [c,Walk.reverse_concat]
    rcases hports with he | he
    · exact hsout (hcs ▸ he ▸ p.getVert_mem_support 1)
    · exact htout (hct ▸ he ▸ p.getVert_mem_support 1)
  have hi2 : 2 ≤ i := by
    by_contra hh
    have hie : i=1 := by omega
    exact hfirst (hie ▸ hi.2.2)
  have hpiu : p.getVert i ≠ u := by
    intro he
    have hinj := (p.isPath_of_length_eq_dist hp).getVert_injOn
      (by change i ≤ p.length; exact hi.2.1)
      (by change 0 ≤ p.length; omega) (he.trans (by simp))
    omega
  obtain ⟨n,hn,hnle⟩ := Walk.mem_support_iff_exists_getVert.mp hi.2.2
  have hnpos : 0 < n := by
    by_contra hh
    have hn0 : n=0 := by omega
    exact hpiu (hn.symm.trans (by simp [hn0]))
  have hnlt : n < c.length := by
    by_contra hh
    have hne : n=c.length := by omega
    exact hpiu (hn.symm.trans (by simp [hne]))
  have hdich := first_contact_minimum_mixed_cycle_even_factor_dichotomy
    G F M hdecomp h hminimum g hFmin c hc hlen hfirstM p hp i hi2 hi.2.1 himin
    n hnpos hnlt hn.symm
  rcases hdich with ⟨hin,hhe⟩ | ⟨hgi,hless,hsum,hpref⟩
  · left
    refine ⟨i,hi2,hhe,hi.2.1,?_,himin⟩
    change c.getVert i = p.getVert i
    exact (congrArg c.getVert hin).trans hn
  · right
    exact ⟨i,hi2,hgi,hi.2.1,hpref⟩
#print axioms even_factor_no_bypass_antipode_or_half_prefix
end GillibertGeodesicDeletion