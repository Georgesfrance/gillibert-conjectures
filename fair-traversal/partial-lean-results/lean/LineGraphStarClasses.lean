import LineGraphAutomorphisms

namespace GillibertFairTraversal
open SimpleGraph

def lineGraphStar {V : Type*} (B : SimpleGraph V) (A : Set V) : SimpleGraph B.edgeSet where
  Adj e f := e ≠ f ∧ ∃ u ∈ A, u ∈ e.val ∧ u ∈ f.val
  symm := ⟨by rintro e f ⟨hne,u,hu,hue,huf⟩; exact ⟨hne.symm,u,hu,huf,hue⟩⟩
  loopless := ⟨by intro e h; exact h.1 rfl⟩

noncomputable instance lineGraphAdjDecidable {V : Type*} (B : SimpleGraph V) :
    DecidableRel B.lineGraph.Adj := Classical.decRel _

noncomputable instance lineGraphStarAdjDecidable {V : Type*} (B : SimpleGraph V) (A : Set V) :
    DecidableRel (lineGraphStar B A).Adj := Classical.decRel _

noncomputable def lineGraphStarClass {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] (A : Set V) : Finset B.lineGraph.edgeSet := by
  classical
  exact Finset.univ.filter fun e => e.val ∈ (lineGraphStar B A).edgeSet

theorem common_vertex_unique {V : Type*} (B : SimpleGraph V)
    (e f : B.edgeSet) (hef : e ≠ f) (u v : V)
    (hue : u ∈ e.val) (huf : u ∈ f.val) (hve : v ∈ e.val) (hvf : v ∈ f.val) : u = v := by
  by_contra huv
  exact hef (Subtype.ext (Sym2.eq_of_ne_mem huv hue hve huf hvf))

theorem lineGraphStarClass_pair_iff {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] (A : Set V)
    (e f : B.edgeSet) (h : B.lineGraph.Adj e f) :
    (⟨s(e,f),h⟩ : B.lineGraph.edgeSet) ∈ lineGraphStarClass B A ↔
      ∃ u ∈ A, u ∈ e.val ∧ u ∈ f.val := by
  classical
  simp only [lineGraphStarClass, Finset.mem_filter, Finset.mem_univ, true_and]
  change (e ≠ f ∧ ∃ u ∈ A, u ∈ e.val ∧ u ∈ f.val) ↔ _
  exact and_iff_right h.1

theorem lineGraphStarClass_compl {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] (A : Set V) :
    lineGraphStarClass B Aᶜ = (lineGraphStarClass B A)ᶜ := by
  classical
  ext z
  rcases z with ⟨z,hz⟩
  induction z using Sym2.ind with
  | _ e f =>
    rw [Finset.mem_compl,lineGraphStarClass_pair_iff B Aᶜ e f hz,
      lineGraphStarClass_pair_iff B A e f hz]
    obtain ⟨hne,u,hue,huf⟩ := B.lineGraph_adj_iff_exists.mp hz
    constructor
    · rintro ⟨v,hv,hve,hvf⟩ ⟨w,hw,hwe,hwf⟩
      have h := common_vertex_unique B e f hne v w hve hvf hwe hwf
      exact hv (h.symm ▸ hw)
    · intro hnot
      refine ⟨u,?_,hue,huf⟩
      intro hu
      exact hnot ⟨u,hu,hue,huf⟩

theorem edge_subtype_incident_card {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] (u : V) :
    (Finset.univ.filter fun e : B.edgeSet => u ∈ e.val).card = B.degree u := by
  classical
  calc
    _ = (B.incidenceFinset u).card := by
      apply Finset.card_bij (fun e _ => e.val)
      · intro e he
        have hu := (Finset.mem_filter.mp he).2
        simpa only [B.mem_incidenceFinset,SimpleGraph.incidenceSet, Set.mem_ofPred_eq] using ⟨e.property,hu⟩
      · intro e he f hf h
        exact Subtype.ext h
      · intro e he
        have hmem : e ∈ B.edgeSet ∧ u ∈ e := by
          simpa only [B.mem_incidenceFinset,SimpleGraph.incidenceSet, Set.mem_ofPred_eq] using he
        exact ⟨⟨e,hmem.1⟩,by simp [hmem.2],rfl⟩
    _ = B.degree u := B.card_incidenceFinset_eq_degree u

theorem lineGraphStar_degree_at_edge {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] (A : Set V)
    (hcross : ∀ {u v}, B.Adj u v → (u ∈ A ↔ v ∉ A))
    {u v : V} (huv : B.Adj u v) (hu : u ∈ A) :
    (lineGraphStar B A).degree ⟨s(u,v),huv⟩ = B.degree u - 1 := by
  classical
  let e : B.edgeSet := ⟨s(u,v),huv⟩
  let T := Finset.univ.filter fun f : B.edgeSet => u ∈ f.val
  have he : e ∈ T := by simp [T,e]
  have hv : v ∉ A := (hcross huv).mp hu
  have hneigh : (lineGraphStar B A).neighborFinset e = T.erase e := by
    ext f
    simp only [SimpleGraph.mem_neighborFinset,Finset.mem_erase,T,Finset.mem_filter,
      Finset.mem_univ,true_and]
    change (e ≠ f ∧ ∃ w ∈ A, w ∈ s(u,v) ∧ w ∈ f.val) ↔ f ≠ e ∧ u ∈ f.val
    constructor
    · rintro ⟨hne,w,hw,hwe,hwf⟩
      rcases Sym2.mem_iff.mp hwe with rfl | rfl
      · exact ⟨hne.symm,hwf⟩
      · exact (hv hw).elim
    · rintro ⟨hne,huf⟩
      exact ⟨hne.symm,u,hu,by simp,huf⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree,hneigh,Finset.card_erase_of_mem he]
  exact congrArg (fun n => n-1) (edge_subtype_incident_card B u)


theorem lineGraphStar_regular {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] (A : Set V)
    (hcross : ∀ {u v}, B.Adj u v → (u ∈ A ↔ v ∉ A))
    (d : ℕ) (hreg : ∀ u, B.degree u = d) (e : B.edgeSet) :
    (lineGraphStar B A).degree e = d - 1 := by
  classical
  rcases e with ⟨e,he⟩
  induction e using Sym2.ind with
  | _ u v =>
    by_cases hu : u ∈ A
    · simpa only [hreg] using lineGraphStar_degree_at_edge B A hcross he hu
    · have hv : v ∈ A := by
        by_contra hv
        exact hu ((hcross he).mpr hv)
      have h := lineGraphStar_degree_at_edge B A hcross he.symm hv
      rw [hreg] at h
      have heq : (⟨s(v,u),he.symm⟩ : B.edgeSet) = ⟨s(u,v),he⟩ :=
        Subtype.ext Sym2.eq_swap
      exact (congrArg (fun z : B.edgeSet => (lineGraphStar B A).degree z) heq).symm.trans h

theorem lineGraphStarClass_card {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] (A : Set V) :
    (lineGraphStarClass B A).card = (lineGraphStar B A).edgeFinset.card := by
  classical
  apply Finset.card_bij (fun e _ => e.val)
  · intro e he
    simpa only [SimpleGraph.mem_edgeFinset] using (Finset.mem_filter.mp he).2
  · intro e he f hf h
    exact Subtype.ext h
  · intro z hz
    have hs : z ∈ (lineGraphStar B A).edgeSet := by simpa using hz
    have hb : z ∈ B.lineGraph.edgeSet := by
      induction z using Sym2.ind with
      | _ e f =>
        obtain ⟨hne,u,hu,hue,huf⟩ := hs
        exact B.lineGraph_adj_iff_exists.mpr ⟨hne,u,hue,huf⟩
    exact ⟨⟨z,hb⟩,by simpa [lineGraphStarClass] using hs,rfl⟩

theorem lineGraphStarClass_card_eq_compl {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] (A : Set V)
    (hcross : ∀ {u v}, B.Adj u v → (u ∈ A ↔ v ∉ A))
    (d : ℕ) (hreg : ∀ u, B.degree u = d) :
    (lineGraphStarClass B A).card = (lineGraphStarClass B A)ᶜ.card := by
  classical
  have hc : ∀ {u v}, B.Adj u v → (u ∈ Aᶜ ↔ v ∉ Aᶜ) := by
    intro u v huv
    have h := hcross huv
    simp only [Set.mem_compl_iff,not_not]
    tauto
  have h₁ := (lineGraphStar B A).sum_degrees_eq_twice_card_edges
  have h₂ := (lineGraphStar B Aᶜ).sum_degrees_eq_twice_card_edges
  simp_rw [lineGraphStar_regular B A hcross d hreg] at h₁
  simp_rw [lineGraphStar_regular B Aᶜ hc d hreg] at h₂
  rw [← lineGraphStarClass_compl, lineGraphStarClass_card, lineGraphStarClass_card]
  omega

theorem lineGraphStarClass_nonempty_of_regular {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] (A : Set V)
    (hcross : ∀ {u v}, B.Adj u v → (u ∈ A ↔ v ∉ A))
    (d : ℕ) (hreg : ∀ u, B.degree u = d) (hd : 2 ≤ d)
    (hne : Nonempty B.edgeSet) : (lineGraphStarClass B A).Nonempty := by
  classical
  obtain ⟨e⟩ := hne
  have hdeg : 0 < (lineGraphStar B A).degree e := by
    rw [lineGraphStar_regular B A hcross d hreg]
    omega
  obtain ⟨f,hf⟩ := ((lineGraphStar B A).degree_pos_iff_exists_adj e).mp hdeg
  have hb : B.lineGraph.Adj e f := by
    obtain ⟨hneq,u,hu,hue,huf⟩ := hf
    exact B.lineGraph_adj_iff_exists.mpr ⟨hneq,u,hue,huf⟩
  refine ⟨⟨s(e,f),hb⟩,?_⟩
  exact (lineGraphStarClass_pair_iff B A e f hb).mpr hf.2

#print axioms lineGraphStarClass_nonempty_of_regular
#print axioms lineGraphStarClass_card_eq_compl

#print axioms lineGraphStarClass_compl
#print axioms lineGraphStar_degree_at_edge
end GillibertFairTraversal
