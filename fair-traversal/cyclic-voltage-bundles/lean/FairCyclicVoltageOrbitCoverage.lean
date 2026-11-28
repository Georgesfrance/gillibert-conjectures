import FairCyclicVoltageEdgeClassAction
import AutEdgeAction
import TwoOrbitFairness

namespace GillibertFairTraversal.CyclicVoltage
open SimpleGraph
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj] (p : ℕ) [NeZero p]
variable (α : V → V → ZMod p)
variable (hα : ∀ u v, H.Adj u v → α v u = -α u v)

theorem seed_inter_class_card {a b : V × ZMod p}
    (q : (bundle H p α hα).Walk a b) (c : Sym2 V) :
    (walkSeedEdges (bundle H p α hα) q ∩ baseEdgeClass H p α hα c).card=
      (q.edges.toFinset.filter fun e => e.map Prod.fst=c).card := by
  classical
  apply Finset.card_bij (fun e _ => e.val)
  · intro e he
    obtain ⟨hs,hc⟩ := Finset.mem_inter.mp he
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ?_,?_⟩
    · simpa only [walkSeedEdges,Finset.mem_filter,Finset.mem_univ,true_and] using hs
    · exact (mem_baseEdgeClass H p α hα c e).mp hc
  · intro e he f hf heq
    exact Subtype.ext heq
  · intro e he
    obtain ⟨hm,hc⟩ := Finset.mem_filter.mp he
    have hm' : e ∈ q.edges := List.mem_toFinset.mp hm
    let f : (bundle H p α hα).edgeSet := ⟨e,q.edges_subset_edgeSet hm'⟩
    refine ⟨f,Finset.mem_inter.mpr ⟨?_,?_⟩,rfl⟩
    · simpa only [walkSeedEdges,Finset.mem_filter,Finset.mem_univ,true_and] using hm'
    · exact (mem_baseEdgeClass H p α hα c f).mpr hc

def rotatedWalkCoverage {a b : V × ZMod p}
    (q : (bundle H p α hα).Walk a b) (e : (bundle H p α hα).edgeSet) : ℕ := by
  classical
  exact (Finset.univ.filter fun g : Multiplicative (ZMod p) =>
    e.val ∈ (q.map ((deckHom H p α hα) g).toHom).edges).card

theorem rotatedWalkCoverage_eq_average {a b : V × ZMod p}
    (q : (bundle H p α hα).Walk a b) (e : (bundle H p α hα).edgeSet) :
    letI := autEdgeAction (bundle H p α hα) (deckHom H p α hα)
    rotatedWalkCoverage H p α hα q e=
      averagedCoverage (Γ := Multiplicative (ZMod p)) (walkSeedEdges (bundle H p α hα) q) e := by
  classical
  let _ := autEdgeAction (bundle H p α hα) (deckHom H p α hα)
  unfold rotatedWalkCoverage averagedCoverage
  congr 1
  apply Finset.filter_congr
  intro g _
  exact mem_mapped_walk_edges_iff (bundle H p α hα) (deckHom H p α hα) q g e

theorem rotatedWalkCoverage_eq_base_class_count {a b : V × ZMod p}
    (q : (bundle H p α hα).Walk a b) (c : Sym2 V)
    (hcard : (baseEdgeClass H p α hα c).card=p)
    (htrans : ∀ x ∈ baseEdgeClass H p α hα c,
      ∀ y ∈ baseEdgeClass H p α hα c,
      ∃ k : ZMod p,(deckRotation H p α hα k).mapEdgeSet x=y)
    (e : (bundle H p α hα).edgeSet) (he : e ∈ baseEdgeClass H p α hα c) :
    rotatedWalkCoverage H p α hα q e=
      (q.edges.toFinset.filter fun e => e.map Prod.fst=c).card := by
  classical
  let _ := autEdgeAction (bundle H p α hα) (deckHom H p α hα)
  have hs : ∀ (g : Multiplicative (ZMod p)) f,
      g • f ∈ baseEdgeClass H p α hα c ↔ f ∈ baseEdgeClass H p α hα c := by
    intro g f
    exact baseEdgeClass_stable H p α hα c g.toAdd f
  have ht : ∀ x ∈ baseEdgeClass H p α hα c,
      ∀ y ∈ baseEdgeClass H p α hα c,
      ∃ g : Multiplicative (ZMod p),g • x=y := by
    intro x hx y hy
    obtain ⟨k,hk⟩ := htrans x hx y hy
    exact ⟨Multiplicative.ofAdd k,hk⟩
  have h := orbit_coverage_equation (Γ := Multiplicative (ZMod p))
    (baseEdgeClass H p α hα c) (walkSeedEdges (bundle H p α hα) q) hs ht e he
  rw [hcard,Fintype.card_multiplicative,ZMod.card] at h
  have havg := Nat.eq_of_mul_eq_mul_left (NeZero.pos p) h
  calc
    _ = averagedCoverage (Γ := Multiplicative (ZMod p))
        (walkSeedEdges (bundle H p α hα) q) e := rotatedWalkCoverage_eq_average H p α hα q e
    _ = (walkSeedEdges (bundle H p α hα) q ∩ baseEdgeClass H p α hα c).card := havg
    _ = _ := seed_inter_class_card H p α hα q c

theorem rotatedWalkCoverage_vertical (hp : 3 ≤ p) {a b : V × ZMod p}
    (q : (bundle H p α hα).Walk a b) (v : V)
    (e : (bundle H p α hα).edgeSet) (he : e ∈ verticalEdgeClass H p α hα v) :
    rotatedWalkCoverage H p α hα q e=
      (q.edges.toFinset.filter fun f => f.map Prod.fst=s(v,v)).card := by
  apply rotatedWalkCoverage_eq_base_class_count H p α hα q s(v,v)
    (verticalEdgeClass_card H p α hα hp v) ?_ e he
  intro x hx y hy
  exact verticalEdgeClass_transitive H p α hα hp v x y hx hy

theorem rotatedWalkCoverage_external {a b : V × ZMod p}
    (q : (bundle H p α hα).Walk a b) (c : H.edgeSet)
    (e : (bundle H p α hα).edgeSet) (he : e ∈ externalEdgeClass H p α hα c) :
    rotatedWalkCoverage H p α hα q e=
      (q.edges.toFinset.filter fun f => f.map Prod.fst=c.val).card := by
  apply rotatedWalkCoverage_eq_base_class_count H p α hα q c.val
    (externalEdgeClass_card_any H p α hα c) ?_ e he
  intro x hx y hy
  exact externalEdgeClass_transitive_any H p α hα c x y hx hy

#print axioms seed_inter_class_card
#print axioms rotatedWalkCoverage_eq_average
#print axioms rotatedWalkCoverage_vertical
#print axioms rotatedWalkCoverage_external
end
end GillibertFairTraversal.CyclicVoltage
