import EulerLineGraphFairness
import LineGraphAutomorphisms
import LineGraphStarClasses

namespace GillibertFairTraversal
open SimpleGraph Finset

variable {V : Type} [Fintype V] [DecidableEq V]
variable (B : SimpleGraph V) [DecidableRel B.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel B.Adj] in
theorem lineGraphStar_map_iff (A : Set V) (φ : B ≃g B)
    (hA : ∀ u, φ u ∈ A ↔ u ∈ A) (e f : B.edgeSet) :
    (lineGraphStar B A).Adj (φ.mapEdgeSet e) (φ.mapEdgeSet f) ↔
      (lineGraphStar B A).Adj e f := by
  change ((φ.mapEdgeSet e ≠ φ.mapEdgeSet f) ∧
    ∃ u ∈ A, u ∈ e.val.map φ ∧ u ∈ f.val.map φ) ↔
    (e ≠ f ∧ ∃ u ∈ A, u ∈ e.val ∧ u ∈ f.val)
  constructor
  · rintro ⟨hne,u,hu,hue,huf⟩
    obtain ⟨v,hve,hvu⟩ := Sym2.mem_map.mp hue
    obtain ⟨w,hwf,hwu⟩ := Sym2.mem_map.mp huf
    have hvw : v = w := φ.injective (hvu.trans hwu.symm)
    subst w
    exact ⟨fun hef => hne (congrArg φ.mapEdgeSet hef),v,(hA v).mp (hvu ▸ hu),hve,hwf⟩
  · rintro ⟨hne,u,hu,hue,huf⟩
    refine ⟨fun h => hne (φ.mapEdgeSet.injective h),φ u,(hA u).mpr hu,?_,?_⟩
    · exact Sym2.mem_map.mpr ⟨u,hue,rfl⟩
    · exact Sym2.mem_map.mpr ⟨u,huf,rfl⟩

/-- Pair transitivity refers to unordered pairs of distinct base edges
incident at a vertex in the specified side of the bipartition. -/
def StarPairTransitive {Γ : Type} [Group Γ] (ρ : Γ →* (B ≃g B)) (A : Set V) : Prop :=
  ∀ e f e' f' : B.edgeSet,
    (lineGraphStar B A).Adj e f → (lineGraphStar B A).Adj e' f' →
    ∃ g : Γ, (s(e,f)).map (ρ g).mapEdgeSet = s(e',f')

theorem lineGraphStarClass_stable {Γ : Type} [Group Γ]
    (ρ : Γ →* (B ≃g B)) (A : Set V)
    (hA : ∀ g u, ρ g u ∈ A ↔ u ∈ A) (g : Γ) (z : B.lineGraph.edgeSet) :
    (lineGraphRepresentation B ρ g).mapEdgeSet z ∈ lineGraphStarClass B A ↔
      z ∈ lineGraphStarClass B A := by
  classical
  rcases z with ⟨z,hz⟩
  induction z using Sym2.ind with
  | _ e f =>
    simp only [lineGraphStarClass,Finset.mem_filter,Finset.mem_univ,true_and]
    change (s((ρ g).mapEdgeSet e,(ρ g).mapEdgeSet f) ∈ (lineGraphStar B A).edgeSet) ↔
      (s(e,f) ∈ (lineGraphStar B A).edgeSet)
    exact lineGraphStar_map_iff B A (ρ g) (hA g) e f

theorem lineGraphStarClass_transitive {Γ : Type} [Group Γ]
    (ρ : Γ →* (B ≃g B)) (A : Set V)
    (hpair : StarPairTransitive B ρ A) :
    ∀ x ∈ lineGraphStarClass B A, ∀ y ∈ lineGraphStarClass B A,
      ∃ g : Γ, (lineGraphRepresentation B ρ g).mapEdgeSet x = y := by
  classical
  rintro ⟨x,hx⟩ hxA ⟨y,hy⟩ hyA
  induction x using Sym2.ind with
  | _ e f =>
    induction y using Sym2.ind with
    | _ e' f' =>
      have h₀ : (lineGraphStar B A).Adj e f := (Finset.mem_filter.mp hxA).2
      have h₁ : (lineGraphStar B A).Adj e' f' := (Finset.mem_filter.mp hyA).2
      obtain ⟨g,hg⟩ := hpair e f e' f' h₀ h₁
      exact ⟨g,Subtype.ext hg⟩

/-- A finite regular bipartite base with an actual nonempty Euler tour
has the catalogue Fair property on its line graph, when a finite base
action preserves the two sides and is transitive on incident unordered
edge pairs on each side. No transitivity of the line graph is assumed. -/
theorem fair_lineGraph_of_regular_bipartite_eulerian_pair_transitive
    {Γ : Type} [Group Γ] [Fintype Γ]
    (A : Set V)
    (hcross : ∀ {u v}, B.Adj u v → (u ∈ A ↔ v ∉ A))
    (d : ℕ) (hreg : ∀ u, B.degree u = d) (hd : 2 ≤ d)
    (ρ : Γ →* (B ≃g B))
    (hA : ∀ g u, ρ g u ∈ A ↔ u ∈ A)
    (hpairA : StarPairTransitive B ρ A)
    (hpairC : StarPairTransitive B ρ Aᶜ)
    {a : V} (p : B.Walk a a) (hp : p.IsEulerian) (hpos : 0 < p.length) :
    Fair B.lineGraph := by
  classical
  let R : Sym2 B.edgeSet → Prop := fun z => z ∈ (lineGraphStar B A).edgeSet
  have hline : LineGraphEuler.lineClass B R = lineGraphStarClass B A := rfl
  have hcenter : ∀ (e f : B.edgeSet) (v : V), e ≠ f → v ∈ e.val → v ∈ f.val →
      (R s(e,f) ↔ v ∈ A) := by
    intro e f v hne hve hvf
    change (e ≠ f ∧ ∃ u ∈ A, u ∈ e.val ∧ u ∈ f.val) ↔ v ∈ A
    rw [and_iff_right hne]
    exact LineGraphEuler.shared_vertex_unique A hne hve hvf
  have hne : Nonempty B.edgeSet := by
    cases p with
    | nil => simp at hpos
    | cons h q => exact ⟨LineGraphEuler.edgeOfAdj h⟩
  have hF := lineGraphStarClass_nonempty_of_regular B A hcross d hreg hd hne
  have hcard := lineGraphStarClass_card_eq_compl B A hcross d hreg
  have hC : (lineGraphStarClass B A)ᶜ.Nonempty := by
    apply Finset.card_pos.mp
    rw [← hcard]
    exact Finset.card_pos.mpr hF
  refine LineGraphEuler.fair_lineGraph_of_eulerian_two_star_orbits B A hcross R hcenter
    (lineGraphRepresentation B ρ) ?_ ?_ ?_ ?_ ?_ ?_ p hp hpos
  · simpa only [hline] using hF
  · simpa only [hline] using hC
  · simpa only [hline] using hcard
  · simpa only [hline] using lineGraphStarClass_stable B ρ A hA
  · simpa only [hline] using lineGraphStarClass_transitive B ρ A hpairA
  · simpa only [hline,← lineGraphStarClass_compl B A] using
      lineGraphStarClass_transitive B ρ Aᶜ hpairC

#print axioms fair_lineGraph_of_regular_bipartite_eulerian_pair_transitive
#print axioms lineGraphStar_map_iff
#print axioms lineGraphStarClass_transitive
end GillibertFairTraversal
