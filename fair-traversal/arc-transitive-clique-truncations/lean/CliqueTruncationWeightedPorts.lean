import TruncationReduction
import ArbitraryPortWeightedPaths
import IntrinsicInvariantFreeGain
import GraphWalkWeight

/-!
Locally certified: map the weighted local paths into actual dart fibres
of cliqueTruncation. This supplies real support blocks for LOW and HIGH,
not assumed weighted edge profiles. Previously certified files are frozen.
-/

namespace GillibertFairTraversal.WeightedTruncationPorts

open SimpleGraph TwoValueFreeGain IntrinsicTwoValueGain
open CompleteWeightReindexing ArbitraryPortWeightedPaths InvariantThresholds

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj]

abbrev Fibre (v : V) := {a : H.Dart // a.fst = v}

def fibreHom (v : V) : (⊤ : SimpleGraph (Fibre H v)) →g cliqueTruncation H where
  toFun := Subtype.val
  map_rel' := by
    intro a b hab
    exact Or.inl ⟨a.2.trans b.2.symm, fun h => hab (Subtype.ext h)⟩

def fibreWeight (w : Sym2 H.Dart → ℝ) (v : V) : Sym2 (Fibre H v) → ℝ :=
  pullbackWeight Subtype.val w

theorem card_fibre {d : ℕ} (hreg : ∀ v, H.degree v = d) (v : V) :
    Fintype.card (Fibre H v) = d := by
  rw [Fintype.card_congr (dartFiberEquiv H v), H.card_neighborSet_eq_degree, hreg]

omit [Fintype V] [DecidableRel H.Adj] in
theorem fibre_map_support {v : V} {a b : Fibre H v}
    (p : (⊤ : SimpleGraph (Fibre H v)).Walk a b) (hp : p.IsHamiltonian)
    (x : H.Dart) : x ∈ (p.map (fibreHom H v)).support ↔ x.fst = v := by
  rw [Walk.support_map, List.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact y.2
  · intro hx
    exact ⟨⟨x, hx⟩, hp.mem_support _, rfl⟩

omit [Fintype V] [DecidableEq V] [DecidableRel H.Adj] in
theorem fibre_map_weight {v : V} (w : Sym2 H.Dart → ℝ)
    {a b : Fibre H v} (p : (⊤ : SimpleGraph (Fibre H v)).Walk a b) :
    graphWalkWeight w (p.map (fibreHom H v)) = walkWeight (fibreWeight H w v) p := by
  exact graphWalkWeight_map w (fibreHom H v) p

/-- A full genuine clique block with both joining ports prescribed. -/
theorem exists_full_block {d : ℕ} (hreg : ∀ v, H.degree v = d) (hd : 4 ≤ d)
    (w : Sym2 H.Dart → ℝ) (D : ℝ) (v : V)
    (hrows : ∀ a : Fibre H v, rowWeight (fibreWeight H w v) a = D)
    (r t : Fibre H v) (hrt : r ≠ t) :
    ∃ p : (cliqueTruncation H).Walk r.val t.val,
      p.IsPath ∧ (∀ x : H.Dart, x ∈ p.support ↔ x.fst = v) ∧
        D ≤ graphWalkWeight w p := by
  obtain ⟨p, hp, hweight⟩ := exists_fixed_endpoint_path_ge_row
    (fibreWeight H w v) D hrows (by rw [card_fibre H hreg]; omega) r t hrt
  refine ⟨p.map (fibreHom H v), ?_, fibre_map_support H p hp, ?_⟩
  · exact (Walk.isPath_map_iff_of_injective Subtype.val_injective).mpr hp.isPath
  · exact hweight.trans_eq (fibre_map_weight H w p).symm

/-- A full clique block with its entry port fixed and its final port free.
The two actual edge values certify that the local range is at least R. -/
theorem exists_free_block {d : ℕ} (hreg : ∀ v, H.degree v = d) (hd : 4 ≤ d)
    (w : Sym2 H.Dart → ℝ) (D R : ℝ) (v : V)
    (hrows : ∀ a : Fibre H v, rowWeight (fibreWeight H w v) a = D)
    (htrans : WeightTransitive (fibreWeight H w v))
    (hexhi : ∃ a b : Fibre H v, a ≠ b ∧ fibreWeight H w v s(a,b) = R)
    (hexlo : ∃ a b : Fibre H v, a ≠ b ∧ fibreWeight H w v s(a,b) = 0)
    (r : Fibre H v) :
    ∃ t : Fibre H v, ∃ p : (cliqueTruncation H).Walk r.val t.val,
      p.IsPath ∧ (∀ x : H.Dart, x ∈ p.support ↔ x.fst = v) ∧
        D + R ≤ graphWalkWeight w p := by
  have hcard : 1 < Fintype.card (Fibre H v) := by rw [card_fibre H hreg]; omega
  let : Nontrivial (Fibre H v) := Fintype.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨t, p, hp, hbound⟩ := IntrinsicInvariantGain.exists_invariant_hamiltonian_free_gain
    (fibreWeight H w v) htrans r
  obtain ⟨a, b, hab, hhi⟩ := hexhi
  obtain ⟨c, e, hce, hlo⟩ := hexlo
  have hw := hbound a b c e hab hce
  rw [hrows, hhi, hlo, sub_zero] at hw
  refine ⟨t, p.map (fibreHom H v), ?_, fibre_map_support H p hp, ?_⟩
  · exact (Walk.isPath_map_iff_of_injective Subtype.val_injective).mpr hp.isPath
  · exact hw.trans_eq (fibre_map_weight H w p).symm

def residualFibreHom (v : V) (s : Fibre H v) :
    (⊤ : SimpleGraph {a : Fibre H v // a ≠ s}) →g cliqueTruncation H where
  toFun a := a.val.val
  map_rel' := by
    intro a b hab
    refine Or.inl ⟨a.val.2.trans b.val.2.symm, ?_⟩
    intro h
    exact hab (Subtype.ext (Subtype.ext h))

omit [Fintype V] [DecidableRel H.Adj] in
theorem residual_map_support {v : V} (s : Fibre H v)
    {a b : {a : Fibre H v // a ≠ s}}
    (p : (⊤ : SimpleGraph {a : Fibre H v // a ≠ s}).Walk a b)
    (hp : p.IsHamiltonian) (x : H.Dart) :
    x ∈ (p.map (residualFibreHom H v s)).support ↔ x.fst = v ∧ x ≠ s.val := by
  rw [Walk.support_map, List.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y.val.2, ?_⟩
    intro h
    exact y.2 (Subtype.ext h)
  · rintro ⟨hxv, hxs⟩
    let y : {a : Fibre H v // a ≠ s} :=
      ⟨⟨x, hxv⟩, fun h => hxs (congrArg Subtype.val h)⟩
    exact ⟨y, hp.mem_support y, rfl⟩

omit [Fintype V] [DecidableEq V] [DecidableRel H.Adj] in
theorem residual_map_weight {v : V} (s : Fibre H v) (w : Sym2 H.Dart → ℝ)
    {a b : {a : Fibre H v // a ≠ s}}
    (p : (⊤ : SimpleGraph {a : Fibre H v // a ≠ s}).Walk a b) :
    graphWalkWeight w (p.map (residualFibreHom H v s)) =
      walkWeight (pullbackWeight Subtype.val (fibreWeight H w v)) p := by
  rw [graphWalkWeight_map]
  congr 1
  funext e
  refine Sym2.inductionOn e ?_
  intro a b
  rfl

/-- The actual split-clique block used in HIGH, after removing singleton s. -/
theorem exists_residual_block {d : ℕ} (hreg : ∀ v, H.degree v = d) (hd : 4 ≤ d)
    (w : Sym2 H.Dart → ℝ) (D : ℝ) (v : V)
    (hrows : ∀ a : Fibre H v, rowWeight (fibreWeight H w v) a = D)
    (s r t : Fibre H v) (hrs : r ≠ s) (hts : t ≠ s) (hrt : r ≠ t) :
    ∃ p : (cliqueTruncation H).Walk r.val t.val,
      p.IsPath ∧ (∀ x : H.Dart, x ∈ p.support ↔ x.fst = v ∧ x ≠ s.val) ∧
        D + (w s(s.val,r.val) + w s(s.val,t.val) - D) / ((d - 3 : ℕ) : ℝ)
          ≤ graphWalkWeight w p := by
  obtain ⟨p, hp, hw⟩ := exists_deleted_port_path_ge_mean
    (fibreWeight H w v) D hrows (by rw [card_fibre H hreg]; exact hd) s r t hrs hts hrt
  have hinj : Function.Injective (residualFibreHom H v s) := by
    intro a b h
    exact Subtype.ext (Subtype.ext h)
  refine ⟨p.map (residualFibreHom H v s), ?_, residual_map_support H s p hp, ?_⟩
  · exact (Walk.isPath_map_iff_of_injective hinj).mpr hp.isPath
  · have hlocal : D + (w s(s.val,r.val) + w s(s.val,t.val) - D) /
        ((d - 3 : ℕ) : ℝ) ≤
        walkWeight (pullbackWeight Subtype.val (fibreWeight H w v)) p := by
      simpa only [card_fibre H hreg, fibreWeight, pullbackWeight, Sym2.map_mk] using hw
    exact hlocal.trans_eq (residual_map_weight H s w p).symm

end GillibertFairTraversal.WeightedTruncationPorts

#print axioms GillibertFairTraversal.WeightedTruncationPorts.exists_full_block
#print axioms GillibertFairTraversal.WeightedTruncationPorts.exists_free_block
#print axioms GillibertFairTraversal.WeightedTruncationPorts.exists_residual_block
