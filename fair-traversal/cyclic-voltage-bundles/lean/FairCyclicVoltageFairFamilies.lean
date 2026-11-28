import FairCyclicVoltageLowCounts
import FairCyclicVoltageHighLift
import FairCyclicVoltageOrbitCoverage
import FiniteFairDoubleWeightedAssembly

/-! SOURCE ONLY. Genuine oriented LOW/HIGH seeds and their actual mapped
walk families. No cardinalities are premises in the family definitions. -/
namespace GillibertFairTraversal.CyclicVoltage
open SimpleGraph
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj]
variable (p : ℕ) [NeZero p] (hp : 3 ≤ p)
variable (α : V → V → ZMod p)
variable (hα : ∀ u v, H.Adj u v → α v u = -α u v)

abbrev PackedWalk (G : SimpleGraph V) := Σ a : V, Σ b : V, G.Walk a b

omit [DecidableRel H.Adj] in
theorem hamiltonian_support_length {u v : V} (q : H.Walk u v)
    (hq : q.IsHamiltonian) : q.support.length=Fintype.card V := by
  have h := Fintype.card_congr hq.getVertEquiv
  simpa only [Fintype.card_fin] using h

def orientedBaseFamily {r : ℕ} (a b : Fin r → V)
    (P : ∀ i,H.Walk (a i) (b i)) (j : Fin r × Bool) : PackedWalk H :=
  if j.2 then ⟨b j.1,a j.1,(P j.1).reverse⟩ else ⟨a j.1,b j.1,P j.1⟩

omit [Fintype V] [DecidableRel H.Adj] in
theorem orientedBaseFamily_isHamiltonian {r : ℕ} (a b : Fin r → V)
    (P : ∀ i,H.Walk (a i) (b i)) (hP : ∀ i,(P i).IsHamiltonian)
    (j : Fin r × Bool) :
    (orientedBaseFamily H a b P j).2.2.IsHamiltonian := by
  rcases j with ⟨i, s⟩
  cases s
  · exact hP i
  · change (P i).reverse.IsHamiltonian
    intro x
    simpa only [Walk.support_reverse,List.count_reverse] using hP i x

def lowFamilySeed {r : ℕ} (a b : Fin r → V)
    (P : ∀ i,H.Walk (a i) (b i)) (hP : ∀ i,(P i).IsHamiltonian)
    (j : Fin r × Bool) :
    Σ x : V × ZMod p, Σ y : V × ZMod p, (bundle H p α hα).Walk x y :=
  lowLift H p hp α hα (orientedBaseFamily H a b P j).2.2
    (orientedBaseFamily_isHamiltonian H a b P hP j) 0

def highFamilySeed (hn : 2 ≤ Fintype.card V)
    {r : ℕ} (a b : Fin r → V)
    (P : ∀ i,H.Walk (a i) (b i)) (hP : ∀ i,(P i).IsHamiltonian)
    (j : Fin r × Bool) :
    Σ x : V × ZMod p, Σ y : V × ZMod p, (bundle H p α hα).Walk x y :=
  highLift H p hp α hα (orientedBaseFamily H a b P j).2.2
    (orientedBaseFamily_isHamiltonian H a b P hP j)
    (by rw [hamiltonian_support_length H _
          (orientedBaseFamily_isHamiltonian H a b P hP j)]; exact hn)

omit [Fintype V] [DecidableRel H.Adj] in
theorem lowFamilySeed_isHamiltonian {r : ℕ} (a b : Fin r → V)
    (P : ∀ i,H.Walk (a i) (b i)) (hP : ∀ i,(P i).IsHamiltonian)
    (j : Fin r × Bool) :
    (lowFamilySeed H p hp α hα a b P hP j).2.2.IsHamiltonian :=
  lowLift_isHamiltonian H p hp α hα _ _ 0

omit [DecidableRel H.Adj] in
theorem highFamilySeed_isHamiltonian (hn : 2 ≤ Fintype.card V)
    {r : ℕ} (a b : Fin r → V)
    (P : ∀ i,H.Walk (a i) (b i)) (hP : ∀ i,(P i).IsHamiltonian)
    (j : Fin r × Bool) :
    (highFamilySeed H p hp α hα hn a b P hP j).2.2.IsHamiltonian :=
  highLift_isHamiltonian H p hp α hα _ _ _

def deckMappedPackedWalk
    (q : Σ x : V × ZMod p, Σ y : V × ZMod p, (bundle H p α hα).Walk x y)
    (g : Multiplicative (ZMod p)) :
    Σ x : V × ZMod p, Σ y : V × ZMod p, (bundle H p α hα).Walk x y :=
  ⟨(deckHom H p α hα g) q.1,
    (deckHom H p α hα g) q.2.1,
    q.2.2.map (deckHom H p α hα g).toHom⟩

omit [Fintype V] [DecidableRel H.Adj] [NeZero p] in
theorem deckMappedPackedWalk_isHamiltonian
    (q : Σ x : V × ZMod p, Σ y : V × ZMod p, (bundle H p α hα).Walk x y)
    (hq : q.2.2.IsHamiltonian) (g : Multiplicative (ZMod p)) :
    (deckMappedPackedWalk H p α hα q g).2.2.IsHamiltonian :=
  mapped_walk_isHamiltonian (bundle H p α hα) (deckHom H p α hα) q.2.2 hq g

omit [Fintype V] [DecidableRel H.Adj] in
theorem deckMappedPackedFamily_coverage
    {I : Type} [Fintype I]
    (S : I → Σ x : V × ZMod p, Σ y : V × ZMod p, (bundle H p α hα).Walk x y)
    (e : (bundle H p α hα).edgeSet) :
    (Finset.univ.filter fun j : I × Multiplicative (ZMod p) =>
      e.val ∈ (deckMappedPackedWalk H p α hα (S j.1) j.2).2.2.edges).card=
      ∑ i : I,rotatedWalkCoverage H p α hα (S i).2.2 e := by
  classical
  change (Finset.univ.filter fun j : I × Multiplicative (ZMod p) =>
      e.val ∈ ((S j.1).2.2.map (deckHom H p α hα j.2).toHom).edges).card=
    ∑ i : I,(Finset.univ.filter fun g : Multiplicative (ZMod p) =>
      e.val ∈ ((S i).2.2.map (deckHom H p α hα g).toHom).edges).card
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [Fintype.sum_prod_type]

theorem lowFamilySeed_vertical_coverage {r : ℕ} (a b : Fin r → V)
    (P : ∀ i,H.Walk (a i) (b i)) (hP : ∀ i,(P i).IsHamiltonian)
    (x : V) (e : (bundle H p α hα).edgeSet)
    (he : e ∈ verticalEdgeClass H p α hα x) :
    (∑ j : Fin r × Bool,rotatedWalkCoverage H p α hα
      (lowFamilySeed H p hp α hα a b P hP j).2.2 e)=2*r*(p-1) := by
  classical
  have hc (j : Fin r × Bool) : rotatedWalkCoverage H p α hα
      (lowFamilySeed H p hp α hα a b P hP j).2.2 e=p-1 := by
    rw [rotatedWalkCoverage_vertical H p α hα hp _ x e he]
    exact lowLift_vertical_seed_count H hp α hα _ _ 0 x
  simp only [hc,Finset.sum_const,Finset.card_univ,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool,smul_eq_mul]
  ring

theorem lowFamilySeed_external_coverage {r k : ℕ} (a b : Fin r → V)
    (P : ∀ i,H.Walk (a i) (b i)) (hP : ∀ i,(P i).IsHamiltonian)
    (hcover : ∀ c ∈ H.edgeSet,
      (Finset.univ.filter fun i => c ∈ (P i).edges).card=k)
    (c : H.edgeSet) (e : (bundle H p α hα).edgeSet)
    (he : e ∈ externalEdgeClass H p α hα c) :
    (∑ j : Fin r × Bool,rotatedWalkCoverage H p α hα
      (lowFamilySeed H p hp α hα a b P hP j).2.2 e)=2*k := by
  classical
  have hc (j : Fin r × Bool) : rotatedWalkCoverage H p α hα
      (lowFamilySeed H p hp α hα a b P hP j).2.2 e=
      if c.val ∈ (P j.1).edges then 1 else 0 := by
    rw [rotatedWalkCoverage_external H p α hα _ c e he]
    dsimp only [lowFamilySeed]
    rw [lowLift_external_seed_count H hp α hα]
    rcases j with ⟨i,s⟩
    cases s
    · rfl
    · simp [orientedBaseFamily,Walk.edges_reverse]
  rw [show (∑ j : Fin r × Bool,rotatedWalkCoverage H p α hα
      (lowFamilySeed H p hp α hα a b P hP j).2.2 e)=
      ∑ j : Fin r × Bool,if c.val ∈ (P j.1).edges then 1 else 0 from
        Finset.sum_congr rfl (fun j _ => hc j)]
  have hf := hcover c.val c.property
  rw [Finset.card_eq_sum_ones,Finset.sum_filter] at hf
  simp only [Fintype.sum_prod_type,Fintype.sum_bool]
  rw [Finset.sum_add_distrib,hf]
  omega

#print axioms orientedBaseFamily_isHamiltonian
#print axioms lowFamilySeed_isHamiltonian
#print axioms highFamilySeed_isHamiltonian
#print axioms deckMappedPackedWalk_isHamiltonian
#print axioms deckMappedPackedFamily_coverage
#print axioms lowFamilySeed_vertical_coverage
#print axioms lowFamilySeed_external_coverage
end
end GillibertFairTraversal.CyclicVoltage
