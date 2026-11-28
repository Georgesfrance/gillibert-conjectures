import CliqueTruncationFibreAction
import FiniteWeightLevels
import UniformWeightShift

/-! SOURCE ONLY until checked. Derive ALL normalized local data from
the actual arc action and invariant ambient weights, using a shared
attained minimum/maximum. None of these data is a final input. -/

namespace GillibertFairTraversal
open SimpleGraph WeightedTruncationPorts TruncationFibreAction
open IntrinsicTwoValueGain InvariantThresholds FiniteWeightLevels

theorem exists_normalized_truncation_weight_data
    {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {d : ℕ} (hreg : ∀ v, H.degree v = d) (hd : 4 ≤ d) (v₀ : V)
    (harc : ∀ a b : H.Dart, ∃ φ : H ≃g H, dartAutomorphism H φ a = b)
    (w : Sym2 H.Dart → ℝ)
    (hw : ∀ (φ : H ≃g H) (e : Sym2 H.Dart),
      w (e.map (cliqueTruncationAutomorphism H φ)) = w e) :
    ∃ shift D R beta : ℝ,
      let W : Sym2 H.Dart → ℝ := fun e => w e - shift
      0 ≤ R ∧
      (∀ a : H.Dart, W s(a,a.symm) = beta) ∧
      (∀ v, ∀ a : Fibre H v, rowWeight (fibreWeight H W v) a = D) ∧
      (∀ v, WeightTransitive (fibreWeight H W v)) ∧
      (∀ v, ∃ a b : Fibre H v, a ≠ b ∧ fibreWeight H W v s(a,b) = R) ∧
      (∀ v, ∃ a b : Fibre H v, a ≠ b ∧ fibreWeight H W v s(a,b) = 0) ∧
      (∀ v, ∀ a b : Fibre H v, a ≠ b →
        0 ≤ fibreWeight H W v s(a,b) ∧ fibreWeight H W v s(a,b) ≤ R) := by
  classical
  have hF (v : V) : Nonempty (Fibre H v) := by
    apply Fintype.card_pos_iff.mp
    rw [card_fibre H hreg]
    omega
  let x₀ : Fibre H v₀ := Classical.choice (hF v₀)
  let : Nontrivial (Fibre H v₀) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [card_fibre H hreg]
    omega)
  obtain ⟨y₀,hy₀⟩ := exists_ne x₀
  let S := edgeValues (fibreWeight H w v₀)
  have hS : S.Nonempty :=
    ⟨fibreWeight H w v₀ s(x₀,y₀),
      (mem_edgeValues_iff _ _).mpr ⟨x₀,y₀,hy₀.symm,rfl⟩⟩
  let lo := S.min' hS
  let hi := S.max' hS
  have hloMem : lo ∈ S := S.min'_mem hS
  have hhiMem : hi ∈ S := S.max'_mem hS
  have hlohi : lo ≤ hi := S.min'_le _ hhiMem
  obtain ⟨loA,loB,hloNe,hloValue⟩ := (mem_edgeValues_iff _ lo).mp hloMem
  obtain ⟨hiA,hiB,hhiNe,hhiValue⟩ := (mem_edgeValues_iff _ hi).mp hhiMem
  have hvalue (v : V) (a b : Fibre H v) (hab : a ≠ b) :
      fibreWeight H w v s(a,b) ∈ S := by
    obtain ⟨c,e,hce,heq⟩ := transfer_local_weight_of_arcTransitive H harc w hw a b hab x₀
    have hc : fibreWeight H w v₀ s(c,e) ∈ S :=
      (mem_edgeValues_iff _ _).mpr ⟨c,e,hce,rfl⟩
    rw [heq] at hc
    exact hc
  let W : Sym2 H.Dart → ℝ := fun e => w e - lo
  have hW (φ : H ≃g H) (e : Sym2 H.Dart) :
      W (e.map (cliqueTruncationAutomorphism H φ)) = W e := by
    change w (e.map (cliqueTruncationAutomorphism H φ)) - lo = w e - lo
    rw [hw]
  have hshift (v : V) (a b : Fibre H v) :
      fibreWeight H W v s(a,b) = fibreWeight H w v s(a,b) - lo := rfl
  refine ⟨lo,rowWeight (fibreWeight H W v₀) x₀,hi-lo,W s(x₀.val,x₀.val.symm),
    sub_nonneg.mpr hlohi,?_,?_,?_,?_,?_,?_⟩
  · intro a
    exact external_weight_eq_of_arcTransitive H harc W hW a x₀.val
  · intro v a
    exact all_fibre_rows_eq_of_arcTransitive H harc W hW a x₀
  · intro v
    exact local_weightTransitive_of_arcTransitive H harc W hW v
  · intro v
    let target : Fibre H v := Classical.choice (hF v)
    obtain ⟨a,b,hab,heq⟩ := transfer_local_weight_of_arcTransitive H harc w hw hiA hiB hhiNe target
    refine ⟨a,b,hab,?_⟩
    rw [hshift,heq,hhiValue]
  · intro v
    let target : Fibre H v := Classical.choice (hF v)
    obtain ⟨a,b,hab,heq⟩ := transfer_local_weight_of_arcTransitive H harc w hw loA loB hloNe target
    refine ⟨a,b,hab,?_⟩
    rw [hshift,heq,hloValue,sub_self]
  · intro v a b hab
    have hlo := S.min'_le _ (hvalue v a b hab)
    have hhi := S.le_max' _ (hvalue v a b hab)
    rw [hshift]
    constructor <;> linarith

#print axioms exists_normalized_truncation_weight_data
end GillibertFairTraversal
