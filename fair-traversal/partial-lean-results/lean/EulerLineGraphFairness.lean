import EulerLineGraphCounts
import TwoOrbitWalkFairness
import CubicTruncationOrbitCounts

namespace GillibertFairTraversal.LineGraphEuler
open SimpleGraph Finset
variable {V : Type} [Fintype V] [DecidableEq V]
variable (B : SimpleGraph V) [DecidableRel B.Adj] [DecidableRel B.lineGraph.Adj]

def lineClass (R : Sym2 B.edgeSet → Prop) [DecidablePred R] : Finset B.lineGraph.edgeSet :=
  Finset.univ.filter fun e => R e.val

theorem lifted_line_seed_count (A : Set V) [DecidablePred (fun v => v ∈ A)]
    (R : Sym2 B.edgeSet → Prop) [DecidablePred R]
    (hcenter : ∀ (e f : B.edgeSet) (v : V), e ≠ f → v ∈ e.val → v ∈ f.val →
      (R s(e,f) ↔ v ∈ A))
    {a b : V} (p : B.Walk a b) (hp : p.IsTrail)
    {e f : B.edgeSet} (q : B.lineGraph.Walk e f) (hq : q.IsHamiltonian)
    (hsupport : q.support = edgeSupport p) :
    (walkSeedEdges B.lineGraph q ∩ lineClass B R).card = interiorCount A p := by
  classical
  rw [lineClass,walkSeedEdges_inter_class_card]
  calc
    _ = ((q.edges.filter fun e => decide (R e)).toFinset).card := by congr 1; ext e; simp
    _ = (q.edges.filter fun e => decide (R e)).length :=
      List.toFinset_card_of_nodup (hq.isPath.isTrail.edges_nodup.filter _)
    _ = q.edges.countP (fun e => decide (R e)) := List.countP_eq_length_filter.symm
    _ = pairCount (fun e f => R s(e,f)) q.support := (pairCount_walk_edges R q).symm
    _ = interiorCount A p := by rw [hsupport]; exact edgeSupport_pairCount A R hcenter p hp

theorem edgeSupport_length {a b : V} (p : B.Walk a b) : (edgeSupport p).length = p.length := by
  have h := congrArg List.length (edgeSupport_map_val p)
  simpa only [List.length_map,Walk.length_edges] using h

/-- Two actual Hamiltonian paths of the line graph, obtained from the Euler
walk and its one-edge cyclic shift, have complementary star-class counts. -/
theorem eulerian_two_complementary_line_paths
    (A : Set V) [DecidablePred (fun v => v ∈ A)]
    (hbip : ∀ {u v : V}, B.Adj u v → (u ∈ A ↔ v ∉ A))
    (R : Sym2 B.edgeSet → Prop) [DecidablePred R]
    (hcenter : ∀ (e f : B.edgeSet) (v : V), e ≠ f → v ∈ e.val → v ∈ f.val →
      (R s(e,f) ↔ v ∈ A))
    {a : V} (p : B.Walk a a) (hp : p.IsEulerian) (hpos : 0 < p.length) :
    ∃ e₀ f₀ e₁ f₁ : B.edgeSet,
      ∃ q₀ : B.lineGraph.Walk e₀ f₀, ∃ q₁ : B.lineGraph.Walk e₁ f₁,
      q₀.IsHamiltonian ∧ q₁.IsHamiltonian ∧
      (walkSeedEdges B.lineGraph q₀).Nonempty ∧
      (walkSeedEdges B.lineGraph q₀ ∩ lineClass B R).card +
        (walkSeedEdges B.lineGraph q₁ ∩ lineClass B R).card = Fintype.card B.edgeSet - 1 := by
  classical
  cases p with
  | nil => simp at hpos
  | @cons a v a h p =>
    have hlen : 0 < p.length := by
      cases p with
      | nil => exact (h.ne rfl).elim
      | cons => simp
    have hshift := euler_shift_isEulerian h p hp
    obtain ⟨e₀,f₀,q₀,hq₀,hs₀⟩ := eulerian_has_hamiltonian_line_walk (Walk.cons h p) hp (by simp)
    obtain ⟨e₁,f₁,q₁,hq₁,hs₁⟩ := eulerian_has_hamiltonian_line_walk (p.concat h) hshift (by simp)
    have hc₀ := lifted_line_seed_count B A R hcenter (Walk.cons h p) hp.isTrail q₀ hq₀ hs₀
    have hc₁ := lifted_line_seed_count B A R hcenter (p.concat h) hshift.isTrail q₁ hq₁ hs₁
    have hl : q₀.length = p.length := by
      have hsupport := congrArg List.length hs₀
      simp only [Walk.length_support,edgeSupport_length,Walk.length_cons] at hsupport
      omega
    refine ⟨e₀,f₀,e₁,f₁,q₀,q₁,hq₀,hq₁,?_,?_⟩
    · apply Finset.card_pos.mp
      rw [walkSeedEdges_card _ q₀ hq₀.isPath.isTrail,hl]
      exact hlen
    · rw [hc₀,hc₁,complementary_euler_line_counts A hbip h p,← hl,hq₀.length_eq]

/-- Exact catalogue Fair property for an Eulerian bipartite base, provided
its two star classes have equal size and a finite action is transitive on
each class. The input is an actual Eulerian walk, not an existence axiom. -/
theorem fair_lineGraph_of_eulerian_two_star_orbits
    {Γ : Type} [Group Γ] [Fintype Γ]
    (A : Set V) [DecidablePred (fun v => v ∈ A)]
    (hbip : ∀ {u v : V}, B.Adj u v → (u ∈ A ↔ v ∉ A))
    (R : Sym2 B.edgeSet → Prop) [DecidablePred R]
    (hcenter : ∀ (e f : B.edgeSet) (v : V), e ≠ f → v ∈ e.val → v ∈ f.val →
      (R s(e,f) ↔ v ∈ A))
    (ρ : Γ →* (B.lineGraph ≃g B.lineGraph))
    (hF : (lineClass B R).Nonempty) (hC : (lineClass B R)ᶜ.Nonempty)
    (hcard : (lineClass B R).card = (lineClass B R)ᶜ.card)
    (hstable : ∀ (g : Γ) e, (ρ g).mapEdgeSet e ∈ lineClass B R ↔ e ∈ lineClass B R)
    (htransF : ∀ x ∈ lineClass B R, ∀ y ∈ lineClass B R, ∃ g : Γ, (ρ g).mapEdgeSet x = y)
    (htransC : ∀ x ∈ (lineClass B R)ᶜ, ∀ y ∈ (lineClass B R)ᶜ, ∃ g : Γ, (ρ g).mapEdgeSet x = y)
    {a : V} (p : B.Walk a a) (hp : p.IsEulerian) (hpos : 0 < p.length) :
    Fair B.lineGraph := by
  classical
  obtain ⟨e₀,f₀,e₁,f₁,q₀,q₁,hq₀,hq₁,hS,hcount⟩ :=
    eulerian_two_complementary_line_paths B A hbip R hcenter p hp hpos
  apply fair_of_balanced_two_orbit_paths B.lineGraph ρ (lineClass B R)
    q₀ q₁ hq₀ hq₁ 1 hF hC hS hstable htransF htransC
  have hs₀ := card_inter_class_add_compl B.lineGraph (walkSeedEdges B.lineGraph q₀) (lineClass B R)
  have hs₁ := card_inter_class_add_compl B.lineGraph (walkSeedEdges B.lineGraph q₁) (lineClass B R)
  rw [walkSeedEdges_card _ q₀ hq₀.isPath.isTrail,hq₀.length_eq] at hs₀
  rw [walkSeedEdges_card _ q₁ hq₁.isPath.isTrail,hq₁.length_eq] at hs₁
  have hcompl : (walkSeedEdges B.lineGraph q₀ ∩ (lineClass B R)ᶜ).card +
      (walkSeedEdges B.lineGraph q₁ ∩ (lineClass B R)ᶜ).card = Fintype.card B.edgeSet - 1 := by omega
  simp only [one_mul]
  rw [hcount,hcompl,hcard]

#print axioms eulerian_two_complementary_line_paths
#print axioms fair_lineGraph_of_eulerian_two_star_orbits
end GillibertFairTraversal.LineGraphEuler
