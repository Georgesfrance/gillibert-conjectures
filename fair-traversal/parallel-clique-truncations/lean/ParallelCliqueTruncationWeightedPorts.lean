import ParallelCliqueTruncationBasics

/-! Verified mapping of existing local weighted HPs into the
actual parallel-port graph. No local paths are supplied in hypotheses. -/

namespace GillibertFairTraversal.ParallelWeightedPorts
open SimpleGraph TwoValueFreeGain IntrinsicTwoValueGain
open CompleteWeightReindexing ArbitraryPortWeightedPaths InvariantThresholds

variable {V : Type} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj] (m : ℕ)

abbrev Fibre (v : V) := ParallelFibre H m v

def fibreHom (v : V) : (⊤ : SimpleGraph (Fibre H m v)) →g parallelCliqueTruncation H m where
  toFun := Subtype.val
  map_rel' := by
    intro a b hab
    exact Or.inl ⟨a.2.trans b.2.symm,fun h => hab (Subtype.ext h)⟩

def fibreWeight (w : Sym2 (ParallelPort H m) → ℝ) (v : V) : Sym2 (Fibre H m v) → ℝ :=
  pullbackWeight Subtype.val w

theorem card_fibre {r : ℕ} (hreg : ∀ v, H.degree v = r) (v : V) :
    Fintype.card (Fibre H m v) = r*m := parallelFibre_card H m r hreg v

omit [Fintype V] [DecidableRel H.Adj] in
theorem fibre_map_support {v : V} {a b : Fibre H m v}
    (p : (⊤ : SimpleGraph (Fibre H m v)).Walk a b) (hp : p.IsHamiltonian)
    (x : ParallelPort H m) :
    x ∈ (p.map (fibreHom H m v)).support ↔ x.1.fst = v := by
  rw [Walk.support_map,List.mem_map]
  constructor
  · rintro ⟨y,_,rfl⟩
    exact y.2
  · intro hx
    exact ⟨⟨x,hx⟩,hp.mem_support _,rfl⟩

omit [Fintype V] [DecidableEq V] [DecidableRel H.Adj] in
theorem fibre_map_weight {v : V} (w : Sym2 (ParallelPort H m) → ℝ)
    {a b : Fibre H m v} (p : (⊤ : SimpleGraph (Fibre H m v)).Walk a b) :
    graphWalkWeight w (p.map (fibreHom H m v)) = walkWeight (fibreWeight H m w v) p :=
  graphWalkWeight_map w (fibreHom H m v) p

theorem exists_full_block {r : ℕ} (hreg : ∀ v, H.degree v = r) (hd : 4 ≤ r*m)
    (w : Sym2 (ParallelPort H m) → ℝ) (D : ℝ) (v : V)
    (hrows : ∀ a : Fibre H m v, rowWeight (fibreWeight H m w v) a = D)
    (s t : Fibre H m v) (hst : s ≠ t) :
    ∃ p : (parallelCliqueTruncation H m).Walk s.val t.val,
      p.IsPath ∧ (∀ x : ParallelPort H m, x ∈ p.support ↔ x.1.fst = v) ∧
        D ≤ graphWalkWeight w p := by
  obtain ⟨p,hp,hw⟩ := exists_fixed_endpoint_path_ge_row
    (fibreWeight H m w v) D hrows (by rw [card_fibre H m hreg]; omega) s t hst
  exact ⟨p.map (fibreHom H m v),(Walk.isPath_map_iff_of_injective Subtype.val_injective).mpr hp.isPath,
    fibre_map_support H m p hp,hw.trans_eq (fibre_map_weight H m w p).symm⟩

theorem exists_free_block {r : ℕ} (hreg : ∀ v, H.degree v = r) (hd : 4 ≤ r*m)
    (w : Sym2 (ParallelPort H m) → ℝ) (D R : ℝ) (v : V)
    (hrows : ∀ a : Fibre H m v, rowWeight (fibreWeight H m w v) a = D)
    (htrans : WeightTransitive (fibreWeight H m w v))
    (hexhi : ∃ a b : Fibre H m v, a ≠ b ∧ fibreWeight H m w v s(a,b) = R)
    (hexlo : ∃ a b : Fibre H m v, a ≠ b ∧ fibreWeight H m w v s(a,b) = 0)
    (s : Fibre H m v) :
    ∃ t : Fibre H m v, ∃ p : (parallelCliqueTruncation H m).Walk s.val t.val,
      p.IsPath ∧ (∀ x : ParallelPort H m, x ∈ p.support ↔ x.1.fst = v) ∧
        D+R ≤ graphWalkWeight w p := by
  have hc : 1 < Fintype.card (Fibre H m v) := by rw [card_fibre H m hreg]; omega
  let : Nontrivial (Fibre H m v) := Fintype.one_lt_card_iff_nontrivial.mp hc
  obtain ⟨t,p,hp,hbound⟩ := IntrinsicInvariantGain.exists_invariant_hamiltonian_free_gain
    (fibreWeight H m w v) htrans s
  obtain ⟨a,b,hab,hhi⟩ := hexhi
  obtain ⟨c,e,hce,hlo⟩ := hexlo
  have hw := hbound a b c e hab hce
  rw [hrows,hhi,hlo,sub_zero] at hw
  exact ⟨t,p.map (fibreHom H m v),(Walk.isPath_map_iff_of_injective Subtype.val_injective).mpr hp.isPath,
    fibre_map_support H m p hp,hw.trans_eq (fibre_map_weight H m w p).symm⟩

def residualFibreHom (v : V) (s : Fibre H m v) :
    (⊤ : SimpleGraph {a : Fibre H m v // a ≠ s}) →g parallelCliqueTruncation H m where
  toFun a := a.val.val
  map_rel' := by
    intro a b hab
    exact Or.inl ⟨a.val.2.trans b.val.2.symm,fun h => hab (Subtype.ext (Subtype.ext h))⟩

omit [Fintype V] [DecidableEq V] [DecidableRel H.Adj] in
theorem residual_map_weight {v : V} (s : Fibre H m v)
    (w : Sym2 (ParallelPort H m) → ℝ) {a b : {a : Fibre H m v // a ≠ s}}
    (p : (⊤ : SimpleGraph {a : Fibre H m v // a ≠ s}).Walk a b) :
    graphWalkWeight w (p.map (residualFibreHom H m v s)) =
      walkWeight (pullbackWeight Subtype.val (fibreWeight H m w v)) p := by
  rw [graphWalkWeight_map]
  congr 1
  funext e
  refine Sym2.inductionOn e ?_
  intro a b
  rfl

theorem exists_residual_block {r : ℕ} (hreg : ∀ v, H.degree v = r) (hd : 4 ≤ r*m)
    (w : Sym2 (ParallelPort H m) → ℝ) (D : ℝ) (v : V)
    (hrows : ∀ a : Fibre H m v, rowWeight (fibreWeight H m w v) a = D)
    (s a b : Fibre H m v) (has : a ≠ s) (hbs : b ≠ s) (hab : a ≠ b) :
    ∃ p : (parallelCliqueTruncation H m).Walk a.val b.val,
      p.IsPath ∧ (∀ x : ParallelPort H m, x ∈ p.support ↔ x.1.fst = v ∧ x ≠ s.val) ∧
        D+(w s(s.val,a.val)+w s(s.val,b.val)-D)/((r*m-3 : ℕ) : ℝ) ≤ graphWalkWeight w p := by
  obtain ⟨p,hp,hw⟩ := exists_deleted_port_path_ge_mean (fibreWeight H m w v) D hrows
    (by rw [card_fibre H m hreg]; exact hd) s a b has hbs hab
  have hsupport (x : ParallelPort H m) :
      x ∈ (p.map (residualFibreHom H m v s)).support ↔ x.1.fst = v ∧ x ≠ s.val := by
    rw [Walk.support_map,List.mem_map]
    constructor
    · rintro ⟨y,_,rfl⟩
      exact ⟨y.val.2,fun he => y.2 (Subtype.ext he)⟩
    · rintro ⟨hx,hs⟩
      exact ⟨⟨⟨x,hx⟩,fun he => hs (congrArg Subtype.val he)⟩,hp.mem_support _,rfl⟩
  refine ⟨p.map (residualFibreHom H m v s),?_,hsupport,?_⟩
  · exact (Walk.isPath_map_iff_of_injective (fun a b h => Subtype.ext (Subtype.ext h))).mpr hp.isPath
  · have hcost : D+(w s(s.val,a.val)+w s(s.val,b.val)-D)/((r*m-3 : ℕ) : ℝ) ≤
        walkWeight (pullbackWeight Subtype.val (fibreWeight H m w v)) p := by
      simpa only [card_fibre H m hreg,fibreWeight,pullbackWeight,Sym2.map_mk] using hw
    exact hcost.trans_eq (residual_map_weight H m s w p).symm

end GillibertFairTraversal.ParallelWeightedPorts

#print axioms GillibertFairTraversal.ParallelWeightedPorts.exists_full_block
#print axioms GillibertFairTraversal.ParallelWeightedPorts.exists_free_block
#print axioms GillibertFairTraversal.ParallelWeightedPorts.exists_residual_block
