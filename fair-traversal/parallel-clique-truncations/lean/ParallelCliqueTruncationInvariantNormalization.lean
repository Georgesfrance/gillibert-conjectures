import ParallelCliqueTruncationFibreAction
import FiniteWeightLevels
import UniformWeightShift

namespace GillibertFairTraversal
open SimpleGraph ParallelWeightedPorts ParallelTruncationFibreAction
open IntrinsicTwoValueGain InvariantThresholds FiniteWeightLevels

/- Draft: all local normalized data are derived from actual arc/copy
symmetry. They are outputs, not extra graph-level premises. -/
theorem exists_normalized_parallel_truncation_weight_data
    {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (m : ℕ) {d : ℕ}
    (hreg : ∀ v,H.degree v=d) (hd : 4≤d*m) (v₀ : V)
    (harc : ∀ a b : H.Dart, ∃ φ : H ≃g H, dartAutomorphism H φ a=b)
    (w : Sym2 (ParallelPort H m) → ℝ)
    (hw : ∀ (φ : H ≃g H) (σ : Equiv.Perm (Fin m))
      (e : Sym2 (ParallelPort H m)),
      w (e.map (parallelCliqueTruncationAutomorphism H m φ σ))=w e) :
    ∃ shift D R beta : ℝ,
      let W : Sym2 (ParallelPort H m) → ℝ := fun e => w e-shift
      0≤R ∧
      (∀ a : ParallelPort H m,W s(a,parallelMate H m a)=beta) ∧
      (∀ v,∀ a : Fibre H m v,rowWeight (fibreWeight H m W v) a=D) ∧
      (∀ v,WeightTransitive (fibreWeight H m W v)) ∧
      (∀ v,∃ a b : Fibre H m v,a≠b ∧ fibreWeight H m W v s(a,b)=R) ∧
      (∀ v,∃ a b : Fibre H m v,a≠b ∧ fibreWeight H m W v s(a,b)=0) ∧
      (∀ v,∀ a b : Fibre H m v,a≠b →
        0≤fibreWeight H m W v s(a,b) ∧ fibreWeight H m W v s(a,b)≤R) := by
  classical
  have hport := parallel_ports_transitive H m harc
  have hF (v : V) : Nonempty (Fibre H m v) := by
    apply Fintype.card_pos_iff.mp
    rw [card_fibre H m hreg]
    omega
  let x₀ : Fibre H m v₀ := Classical.choice (hF v₀)
  let : Nontrivial (Fibre H m v₀) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [card_fibre H m hreg]
    omega)
  obtain ⟨y₀,hy₀⟩ := exists_ne x₀
  let S := edgeValues (fibreWeight H m w v₀)
  have hS : S.Nonempty :=
    ⟨fibreWeight H m w v₀ s(x₀,y₀),
      (mem_edgeValues_iff _ _).mpr ⟨x₀,y₀,hy₀.symm,rfl⟩⟩
  let lo := S.min' hS
  let hi := S.max' hS
  have hloMem : lo∈S := S.min'_mem hS
  have hhiMem : hi∈S := S.max'_mem hS
  have hlohi : lo≤hi := S.min'_le _ hhiMem
  obtain ⟨loA,loB,hloNe,hloValue⟩ := (mem_edgeValues_iff _ lo).mp hloMem
  obtain ⟨hiA,hiB,hhiNe,hhiValue⟩ := (mem_edgeValues_iff _ hi).mp hhiMem
  have hvalue (v : V) (a b : Fibre H m v) (hab : a≠b) :
      fibreWeight H m w v s(a,b)∈S := by
    obtain ⟨c,e,hce,heq⟩ := transfer_local_weight_of_arcTransitive H m hport w hw a b hab x₀
    have hc : fibreWeight H m w v₀ s(c,e)∈S :=
      (mem_edgeValues_iff _ _).mpr ⟨c,e,hce,rfl⟩
    rw [heq] at hc
    exact hc
  let W : Sym2 (ParallelPort H m) → ℝ := fun e => w e-lo
  have hW (φ : H ≃g H) (σ : Equiv.Perm (Fin m))
      (e : Sym2 (ParallelPort H m)) :
      W (e.map (parallelCliqueTruncationAutomorphism H m φ σ))=W e := by
    change w (e.map (parallelCliqueTruncationAutomorphism H m φ σ))-lo=w e-lo
    rw [hw]
  have hshift (v : V) (a b : Fibre H m v) :
      fibreWeight H m W v s(a,b)=fibreWeight H m w v s(a,b)-lo := rfl
  refine ⟨lo,rowWeight (fibreWeight H m W v₀) x₀,hi-lo,
    W s(x₀.val,parallelMate H m x₀.val),sub_nonneg.mpr hlohi,?_,?_,?_,?_,?_,?_⟩
  · intro a
    exact external_weight_eq_of_arcTransitive H m hport W hW a x₀.val
  · intro v a
    exact all_fibre_rows_eq_of_arcTransitive H m hport W hW a x₀
  · intro v
    exact local_weightTransitive_of_arcTransitive H m hport W hW v
  · intro v
    let target : Fibre H m v := Classical.choice (hF v)
    obtain ⟨a,b,hab,heq⟩ := transfer_local_weight_of_arcTransitive H m hport w hw hiA hiB hhiNe target
    refine ⟨a,b,hab,?_⟩
    rw [hshift,heq,hhiValue]
  · intro v
    let target : Fibre H m v := Classical.choice (hF v)
    obtain ⟨a,b,hab,heq⟩ := transfer_local_weight_of_arcTransitive H m hport w hw loA loB hloNe target
    refine ⟨a,b,hab,?_⟩
    rw [hshift,heq,hloValue,sub_self]
  · intro v a b hab
    have hlo := S.min'_le _ (hvalue v a b hab)
    have hhi := S.le_max' _ (hvalue v a b hab)
    rw [hshift]
    constructor <;> linarith

#print axioms exists_normalized_parallel_truncation_weight_data
end GillibertFairTraversal
