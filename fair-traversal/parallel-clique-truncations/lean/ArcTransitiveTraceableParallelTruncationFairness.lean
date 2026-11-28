import ParallelTruncationNormalizedWeightedBound
import ParallelCliqueTruncationInvariantNormalization
import ParallelCliqueTruncationUniformCoefficient
import InvariantUniformHamiltonianCriterion

/-!
Lean-verified conditional class theorem with only base regularity,
actual arc-transitivity, and actual base traceability as inputs. All
normalization constants, local weighted conditions, LOW/HIGH walks,
averaging, and exact positive integer Fair multiplicities are derived.
This class theorem is not the full Fair Traversal catalogue statement.
-/

namespace GillibertFairTraversal

open SimpleGraph ParallelWeightedPorts ParallelTruncationNormalizedBound
open IntrinsicTwoValueGain CompleteWeightReindexing

theorem fair_parallelCliqueTruncation_of_traceable_arcTransitive
    {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (m d : ℕ) (hreg : ∀ v, H.degree v = d) (hd : 2 ≤ d) (hm : 2 ≤ m)
    (harc : ∀ a b : H.Dart, ∃ φ : H ≃g H, dartAutomorphism H φ a = b)
    (htrace : ∃ a b : V, ∃ p : H.Walk a b, p.IsHamiltonian) :
    Fair (parallelCliqueTruncation H m) := by
  classical
  obtain ⟨a,b,p,hp⟩ := htrace
  let G := parallelCliqueTruncation H m
  have hN : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨a⟩
  have hdm : 4 ≤ d*m := by nlinarith
  have hM : Fintype.card (ParallelPort H m) = (d*m)*Fintype.card V := parallelPort_card H m d hreg
  have hMtwo : 2 ≤ Fintype.card (ParallelPort H m) := by rw [hM]; nlinarith
  have hF : Nonempty (Fibre H m a) := Fintype.card_pos_iff.mp (by rw [card_fibre H m hreg]; omega)
  let z : ParallelPort H m := (Classical.choice hF).val
  have hedge : Nonempty G.edgeSet := ⟨⟨s(z,parallelMate H m z),by
    change G.Adj z (parallelMate H m z)
    exact Or.inr rfl⟩⟩
  have hE : 0 < Fintype.card G.edgeSet := Fintype.card_pos_iff.mpr hedge
  let : Finite (H ≃g H) := Finite.of_injective (fun φ : H ≃g H => φ.toEquiv) (by
    intro φ ψ h
    ext x
    exact congrArg (fun e : V ≃ V => e x) h)
  let : Fintype (H ≃g H) := Fintype.ofFinite _
  let ρ : ((H ≃g H) × Equiv.Perm (Fin m)) →* (G ≃g G) := parallelCliqueTruncationAutomorphismHom H m
  apply fair_of_invariant_uniform_weighted_hamiltonian_bound G ρ hMtwo hE
  intro w hw
  have hw' (φ : H ≃g H) (σ : Equiv.Perm (Fin m)) (e : Sym2 (ParallelPort H m)) :
      w (e.map (parallelCliqueTruncationAutomorphism H m φ σ)) = w e := hw (φ,σ) e
  obtain ⟨shift,D,R,beta,hR,hbeta,hrows,htrans,hexhi,hexlo,hinterval⟩ :=
    exists_normalized_parallel_truncation_weight_data H m hreg hdm a harc w hw'
  let W : Sym2 (ParallelPort H m) → ℝ := fun e => w e-shift
  obtain ⟨c₀,e₀,P,hP,hcost⟩ := exists_normalized_weighted_hamiltonian_bound H m hreg hd hm
    p hp W D R beta hR hbeta hrows htrans hexhi hexlo hinterval
  have hEr : (0 : ℝ) < Fintype.card G.edgeSet := by exact_mod_cast hE
  let coeff : ℝ := ((Fintype.card (ParallelPort H m)-1 : ℕ) : ℝ)/(Fintype.card G.edgeSet : ℝ)
  have hcoeff : coeff*(Fintype.card G.edgeSet : ℝ) =
      ((Fintype.card (ParallelPort H m)-1 : ℕ) : ℝ) := div_mul_cancel₀ _ (ne_of_gt hEr)
  have huniform := parallel_truncation_uniform_weight_formula H m d hreg hN (by nlinarith : 1 ≤ d*m)
    W D beta hrows hbeta
  have hnorm : coeff*(∑ e : G.edgeSet,(w e.val-shift)) ≤ graphWalkWeight W P := by
    exact huniform.trans_le (by simpa only [Nat.cast_mul] using hcost)
  have horiginal := hamiltonian_weighted_bound_of_uniform_shift w shift coeff P hP hcoeff hnorm
  refine ⟨c₀,e₀,P,hP,?_⟩
  convert horiginal using 1; ring

#print axioms fair_parallelCliqueTruncation_of_traceable_arcTransitive

end GillibertFairTraversal
