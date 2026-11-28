import TruncationNormalizedWeightedBound
import TruncationInvariantNormalization
import TruncationTotalWeight
import InvariantUniformHamiltonianCriterion

/-!
Locally verified conditional class theorem with only base regularity,
actual arc-transitivity, and actual base traceability as inputs. All
normalization constants, local weighted conditions, LOW/HIGH walks,
averaging, and exact positive integer Fair multiplicities are derived.
This class theorem is not the full Fair Traversal catalogue statement.
-/

namespace GillibertFairTraversal

open SimpleGraph WeightedTruncationPorts TruncationNormalizedBound
open IntrinsicTwoValueGain CompleteWeightReindexing

theorem fair_cliqueTruncation_of_traceable_arcTransitive
    {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (d : ℕ) (hreg : ∀ v, H.degree v = d) (hd : 4 ≤ d)
    (harc : ∀ a b : H.Dart, ∃ φ : H ≃g H, dartAutomorphism H φ a = b)
    (htrace : ∃ a b : V, ∃ p : H.Walk a b, p.IsHamiltonian) :
    Fair (cliqueTruncation H) := by
  classical
  obtain ⟨a,b,p,hp⟩ := htrace
  let G := cliqueTruncation H
  have hN : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨a⟩
  have hM : Fintype.card H.Dart = d*Fintype.card V := cliqueTruncation_card_vertices H d hreg
  have hMtwo : 2 ≤ Fintype.card H.Dart := by rw [hM]; nlinarith
  have hF : Nonempty (Fibre H a) := Fintype.card_pos_iff.mp (by rw [card_fibre H hreg]; omega)
  let z : H.Dart := (Classical.choice hF).val
  have hedge : Nonempty G.edgeSet := ⟨⟨s(z,z.symm),by
    change G.Adj z z.symm
    exact Or.inr rfl⟩⟩
  have hE : 0 < Fintype.card G.edgeSet := Fintype.card_pos_iff.mpr hedge
  let : Finite (H ≃g H) := Finite.of_injective (fun φ : H ≃g H => φ.toEquiv) (by
    intro φ ψ h
    ext x
    exact congrArg (fun e : V ≃ V => e x) h)
  let : Fintype (H ≃g H) := Fintype.ofFinite _
  let ρ : (H ≃g H) →* (G ≃g G) := cliqueTruncationAutomorphismHom H
  apply fair_of_invariant_uniform_weighted_hamiltonian_bound G ρ hMtwo hE
  intro w hw
  have hw' (φ : H ≃g H) (e : Sym2 H.Dart) :
      w (e.map (cliqueTruncationAutomorphism H φ)) = w e := hw φ e
  obtain ⟨shift,D,R,beta,hR,hbeta,hrows,htrans,hexhi,hexlo,hinterval⟩ :=
    exists_normalized_truncation_weight_data H hreg hd a harc w hw'
  let W : Sym2 H.Dart → ℝ := fun e => w e-shift
  obtain ⟨c₀,e₀,P,hP,hcost⟩ := exists_normalized_weighted_hamiltonian_bound H hreg hd
    p hp W D R beta hR hbeta hrows htrans hexhi hexlo hinterval
  have htotal : 2*(∑ e : G.edgeSet,W e.val) =
      (Fintype.card V : ℝ)*(d : ℝ)*(D+beta) :=
    truncation_total_weight_eq H d hreg W D beta hrows hbeta
  have honesRows : ∀ v, ∀ x : Fibre H v,
      rowWeight (fibreWeight H (fun _ => (1 : ℝ)) v) x = ((d-1 : ℕ) : ℝ) := by
    intro v x
    simp [rowWeight,fibreWeight,pullbackWeight,card_fibre H hreg]
  have hedgeCount := truncation_total_weight_eq H d hreg (fun _ => (1 : ℝ))
    ((d-1 : ℕ) : ℝ) 1 honesRows (fun _ => rfl)
  have hd1 : 1 ≤ d := by omega
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
    Nat.cast_sub hd1,Nat.cast_one,sub_add_cancel] at hedgeCount
  have hEr : (0 : ℝ) < Fintype.card G.edgeSet := by exact_mod_cast hE
  have hNr : (0 : ℝ) < Fintype.card V := by exact_mod_cast hN
  have hdr : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hMr : (Fintype.card H.Dart : ℝ) = (Fintype.card V : ℝ)*(d : ℝ) := by
    rw [hM,Nat.cast_mul]
    ring
  have hMone : 1 ≤ Fintype.card H.Dart := by omega
  let coeff : ℝ := ((Fintype.card H.Dart-1 : ℕ) : ℝ)/(Fintype.card G.edgeSet : ℝ)
  have hcoeff : coeff*(Fintype.card G.edgeSet : ℝ) =
      ((Fintype.card H.Dart-1 : ℕ) : ℝ) := div_mul_cancel₀ _ (ne_of_gt hEr)
  have huniform : coeff*(∑ e : G.edgeSet,W e.val) =
      ((Fintype.card V : ℝ)*(d : ℝ)-1)*(D+beta)/(d : ℝ) := by
    have hmrepr : (Fintype.card G.edgeSet : ℝ) =
        (Fintype.card V : ℝ)*(d : ℝ)*(d : ℝ)/2 := by linarith [hedgeCount]
    have hsumrepr : (∑ e : G.edgeSet,W e.val) =
        (Fintype.card V : ℝ)*(d : ℝ)*(D+beta)/2 := by linarith [htotal]
    dsimp only [coeff]
    rw [Nat.cast_sub hMone,Nat.cast_one,hMr,hmrepr,hsumrepr]
    field_simp [ne_of_gt hNr,ne_of_gt hdr]
  have hnorm : coeff*(∑ e : G.edgeSet,(w e.val-shift)) ≤ graphWalkWeight W P := by
    exact huniform.trans_le hcost
  have horiginal := hamiltonian_weighted_bound_of_uniform_shift w shift coeff P hP hcoeff hnorm
  refine ⟨c₀,e₀,P,hP,?_⟩
  convert horiginal using 1; ring

#print axioms fair_cliqueTruncation_of_traceable_arcTransitive

end GillibertFairTraversal
