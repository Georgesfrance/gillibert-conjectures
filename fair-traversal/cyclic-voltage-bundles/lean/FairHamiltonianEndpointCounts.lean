import TruncationReduction
import FairCyclicBundleBalance

/-! Lean-verified. Endpoint counts are derived from actual Hamiltonian
walks and actual Fair edge coverage, not supplied as graph hypotheses. -/
namespace GillibertFairTraversal
open SimpleGraph

theorem walk_incident_count_add_endpoints
    {V : Type} [DecidableEq V] {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (x : V) :
    (p.edges.countP fun e => x ∈ e) + (if x=a then 1 else 0) +
      (if x=b then 1 else 0) = 2*p.support.count x := by
  induction p with
  | @nil u =>
    by_cases h : x=u
    · subst x
      simp
    · have h' : u ≠ x := Ne.symm h
      simp [h,h']
  | @cons a b c hab p ih =>
    have hne : a ≠ b := hab.ne
    have hcount : (Walk.cons hab p).support.count x =
        p.support.count x+(if x=a then 1 else 0) := by
      rw [Walk.support_cons,List.count_cons]
      by_cases h : x=a
      · subst x
        simp
      · have h' : a ≠ x := Ne.symm h
        simp [h,h']
    have hincident : ((Walk.cons hab p).edges.countP fun e => x ∈ e) =
        (p.edges.countP fun e => x ∈ e)+(if x=a then 1 else 0)+(if x=b then 1 else 0) := by
      simp only [Walk.edges_cons,List.countP_cons]
      by_cases ha : x=a <;> by_cases hb : x=b <;> simp_all [Sym2.mem_iff]
    rw [hcount,hincident]
    omega

theorem fair_family_restricted_incidence
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r k : ℕ) (a b : Fin r → V) (P : ∀ i,G.Walk (a i) (b i))
    (hcover : ∀ e ∈ G.edgeSet,(Finset.univ.filter fun i => e ∈ (P i).edges).card=k)
    (T : Finset (Sym2 V)) (hT : ∀ e ∈ T,e ∈ G.edgeSet) :
    (∑ i : Fin r,(T.filter fun e => e ∈ (P i).edges).card)=T.card*k := by
  classical
  calc
    _ = ∑ e ∈ T,(Finset.univ.filter fun i : Fin r => e ∈ (P i).edges).card := by
      simpa only [List.mem_toFinset] using
        restricted_incidence_total (fun i => (P i).edges.toFinset) T
    _ = ∑ _e ∈ T,k := by
      apply Finset.sum_congr rfl
      intro e he
      exact hcover e (hT e he)
    _ = _ := by simp

theorem fair_regular_family_counting_identities
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (delta r k : ℕ)
    (hreg : ∀ v,G.degree v=delta)
    (a b : Fin r → V) (P : ∀ i,G.Walk (a i) (b i))
    (hP : ∀ i,(P i).IsHamiltonian)
    (hcover : ∀ e ∈ G.edgeSet,(Finset.univ.filter fun i => e ∈ (P i).edges).card=k) :
    2*r*(Fintype.card V-1)=Fintype.card V*delta*k ∧
      ∀ v,delta*k+(∑ i : Fin r,((if v=a i then 1 else 0)+(if v=b i then 1 else 0)))=2*r := by
  classical
  have hrow (i : Fin r) :
      (G.edgeFinset.filter fun e => e ∈ (P i).edges).card=Fintype.card V-1 := by
    have heq : G.edgeFinset.filter (fun e => e ∈ (P i).edges)=(P i).edges.toFinset := by
      ext e
      constructor
      · intro h
        exact List.mem_toFinset.mpr (Finset.mem_filter.mp h).2
      · intro h
        have hm := List.mem_toFinset.mp h
        exact Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr ((P i).edges_subset_edgeSet hm),hm⟩
    rw [heq,List.toFinset_card_of_nodup (hP i).isPath.isTrail.edges_nodup,
      Walk.length_edges,(hP i).length_eq]
  have htotal := fair_family_restricted_incidence G r k a b P hcover G.edgeFinset
    (fun e he => G.mem_edgeFinset.mp he)
  simp only [hrow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at htotal
  have hdegrees := G.sum_degrees_eq_twice_card_edges
  simp only [hreg,Finset.sum_const,Finset.card_univ,smul_eq_mul] at hdegrees
  have hdegreesK := congrArg (fun x : ℕ => x*k) hdegrees
  refine ⟨by nlinarith,?_⟩
  intro v
  have hinc (i : Fin r) :
      (G.incidenceFinset v |>.filter fun e => e ∈ (P i).edges).card=
        (P i).edges.countP (fun e => v ∈ e) := by
    have heq : (G.incidenceFinset v).filter (fun e => e ∈ (P i).edges)=
        ((P i).edges.filter (fun e => v ∈ e)).toFinset := by
      ext e
      constructor
      · intro h
        obtain ⟨he,hm⟩ := Finset.mem_filter.mp h
        have hv : v ∈ e := (show e ∈ G.edgeSet ∧ v ∈ e from by
          simpa only [G.mem_incidenceFinset,SimpleGraph.incidenceSet,Set.mem_ofPred_eq] using he).2
        exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hm,by simpa using hv⟩)
      · intro h
        obtain ⟨hm,hv⟩ := List.mem_filter.mp (List.mem_toFinset.mp h)
        have hv' : v ∈ e := by simpa using hv
        apply Finset.mem_filter.mpr
        refine ⟨?_,hm⟩
        simpa only [G.mem_incidenceFinset,SimpleGraph.incidenceSet,Set.mem_ofPred_eq] using
          ⟨(P i).edges_subset_edgeSet hm,hv'⟩
    rw [heq,List.toFinset_card_of_nodup ((hP i).isPath.isTrail.edges_nodup.filter _)]
    exact List.countP_eq_length_filter.symm
  have hsum := fair_family_restricted_incidence G r k a b P hcover (G.incidenceFinset v) (by
    intro e he
    exact (show e ∈ G.edgeSet ∧ v ∈ e from by
      simpa only [G.mem_incidenceFinset,SimpleGraph.incidenceSet,Set.mem_ofPred_eq] using he).1)
  simp only [hinc,G.card_incidenceFinset_eq_degree,hreg] at hsum
  have hpoint (i : Fin r) :
      (P i).edges.countP (fun e => v ∈ e)+
        ((if v=a i then 1 else 0)+(if v=b i then 1 else 0))=2 := by
    have hh := walk_incident_count_add_endpoints (P i) v
    rw [hP i v] at hh
    simpa only [Nat.mul_one,Nat.add_assoc] using hh
  have hs : (∑ i : Fin r, ((P i).edges.countP (fun e => v ∈ e)+
      ((if v=a i then 1 else 0)+(if v=b i then 1 else 0)))) = ∑ _i : Fin r, 2 :=
    Finset.sum_congr rfl (fun i _ => hpoint i)
  rw [Finset.sum_add_distrib] at hs
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hs
  rw [hsum] at hs
  nlinarith

theorem exists_uniform_endpoint_count_of_fair_regular_family
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (delta r k : ℕ)
    (hN : 2 ≤ Fintype.card V) (hreg : ∀ v,G.degree v=delta)
    (a b : Fin r → V) (P : ∀ i,G.Walk (a i) (b i))
    (hP : ∀ i,(P i).IsHamiltonian)
    (hcover : ∀ e ∈ G.edgeSet,(Finset.univ.filter fun i => e ∈ (P i).edges).card=k) :
    ∃ t : ℕ,t=2*r-delta*k ∧
      2*r*(Fintype.card V-1)=Fintype.card V*delta*k ∧
      delta*k+t=2*r ∧ t*(Fintype.card V-1)=delta*k ∧
      ∀ v,(∑ i : Fin r,((if v=a i then 1 else 0)+(if v=b i then 1 else 0)))=t := by
  obtain ⟨hfamily,he⟩ := fair_regular_family_counting_identities G delta r k hreg a b P hP hcover
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  let t := 2*r-delta*k
  have ht : delta*k+t=2*r := by dsimp [t]; have := he v; omega
  refine ⟨t,rfl,hfamily,ht,
    cyclic_bundle_endpoint_relation _ _ _ _ _ hN hfamily ht,?_⟩
  intro x
  have := he x
  dsimp [t]
  omega

#print axioms walk_incident_count_add_endpoints
#print axioms fair_family_restricted_incidence
#print axioms fair_regular_family_counting_identities
#print axioms exists_uniform_endpoint_count_of_fair_regular_family
end GillibertFairTraversal