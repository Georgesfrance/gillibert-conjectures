import ParallelCliqueTruncationAutomorphisms
import ParallelCliqueTruncationWeightedPorts

/-!
Locally verified derivation of local transitivity of the actual port weights from
genuine arc-transitivity of the base and invariance of ambient weights.
No local WeightTransitive hypothesis is supplied to the final lemma.
-/

namespace GillibertFairTraversal.ParallelTruncationFibreAction

open SimpleGraph ParallelWeightedPorts
open CompleteWeightReindexing InvariantThresholds

variable {V : Type} (H : SimpleGraph V) (m : ℕ)

/-- Product action transitivity is derived from base arcs, with an
actual permutation of copy labels; it is not a final extra assumption. -/
theorem parallel_ports_transitive
    (harc : ∀ a b : H.Dart, ∃ φ : H ≃g H, dartAutomorphism H φ a = b) :
    ∀ a b : ParallelPort H m, ∃ (φ : H ≃g H) (σ : Equiv.Perm (Fin m)),
      parallelPortPermutation H m φ σ a = b := by
  intro a b
  obtain ⟨φ,hφ⟩ := harc a.1 b.1
  refine ⟨φ,Equiv.swap a.2 b.2,?_⟩
  apply Prod.ext
  · exact hφ
  · change Equiv.swap a.2 b.2 a.2 = b.2
    simp

/-- An automorphism sends the complete port fibre at v to that at phi(v). -/
def fibreEquiv (φ : H ≃g H) (σ : Equiv.Perm (Fin m)) (v : V) : Fibre H m v ≃ Fibre H m (φ v) where
  toFun a := ⟨parallelPortPermutation H m φ σ a.val, by
    change φ a.val.1.fst = φ v
    rw [a.property]⟩
  invFun a := ⟨parallelPortPermutation H m φ.symm σ.symm a.val, by
    change φ.symm a.val.1.fst = v
    rw [a.property,φ.symm_apply_apply]⟩
  left_inv a := by
    apply Subtype.ext
    exact (parallelPortPermutation H m φ σ).left_inv a.val
  right_inv a := by
    apply Subtype.ext
    exact (parallelPortPermutation H m φ σ).right_inv a.val

/-- The genuine stabilizer of a base vertex acts on its ports. -/
def fibreStabilizerEquiv (φ : H ≃g H) (σ : Equiv.Perm (Fin m)) (v : V) (hv : φ v = v) :
    Equiv.Perm (Fibre H m v) where
  toFun a := ⟨parallelPortPermutation H m φ σ a.val, by
    change φ a.val.1.fst = v
    rw [a.property,hv]⟩
  invFun a := ⟨parallelPortPermutation H m φ.symm σ.symm a.val, by
    change φ.symm a.val.1.fst = v
    rw [a.property]
    apply φ.injective
    simpa only [φ.apply_symm_apply] using hv.symm⟩
  left_inv a := by
    apply Subtype.ext
    exact (parallelPortPermutation H m φ σ).left_inv a.val
  right_inv a := by
    apply Subtype.ext
    exact (parallelPortPermutation H m φ σ).right_inv a.val

theorem fibre_weight_equiv (w : Sym2 (ParallelPort H m) → ℝ)
    (hw : ∀ (φ : H ≃g H) (σ : Equiv.Perm (Fin m)) (e : Sym2 (ParallelPort H m)),
      w (e.map (parallelCliqueTruncationAutomorphism H m φ σ)) = w e)
    (φ : H ≃g H) (σ : Equiv.Perm (Fin m)) (v : V) (x y : Fibre H m v) :
    fibreWeight H m w (φ v) s(fibreEquiv H m φ σ v x,fibreEquiv H m φ σ v y) =
      fibreWeight H m w v s(x,y) := by
  exact hw φ σ s(x.val,y.val)

/-- Arc-transitivity and invariant ambient weights imply the intrinsic
weighted transitivity needed by the certified local free-gain theorem. -/
theorem local_weightTransitive_of_arcTransitive
    (hport : ∀ a b : ParallelPort H m, ∃ (φ : H ≃g H) (σ : Equiv.Perm (Fin m)), parallelPortPermutation H m φ σ a = b)
    (w : Sym2 (ParallelPort H m) → ℝ)
    (hw : ∀ (φ : H ≃g H) (σ : Equiv.Perm (Fin m)) (e : Sym2 (ParallelPort H m)),
      w (e.map (parallelCliqueTruncationAutomorphism H m φ σ)) = w e)
    (v : V) : WeightTransitive (fibreWeight H m w v) := by
  intro x y
  obtain ⟨φ,σ,hφ⟩ := hport x.val y.val
  have hv : φ v = v := by
    have hh := congrArg (fun a : ParallelPort H m => a.1.fst) hφ
    change φ x.val.1.fst = y.val.1.fst at hh
    simpa only [x.property,y.property] using hh
  let e := fibreStabilizerEquiv H m φ σ v hv
  refine ⟨e, ?_, ?_⟩
  · apply Subtype.ext
    exact hφ
  · intro a b _
    exact hw φ σ s(a.val,b.val)

/-- External weights form one genuine orbit already under base arcs. -/
theorem external_weight_eq_of_arcTransitive
    (hport : ∀ a b : ParallelPort H m, ∃ (φ : H ≃g H) (σ : Equiv.Perm (Fin m)), parallelPortPermutation H m φ σ a = b)
    (w : Sym2 (ParallelPort H m) → ℝ)
    (hw : ∀ (φ : H ≃g H) (σ : Equiv.Perm (Fin m)) (e : Sym2 (ParallelPort H m)),
      w (e.map (parallelCliqueTruncationAutomorphism H m φ σ)) = w e)
    (a b : ParallelPort H m) : w s(a,parallelMate H m a) = w s(b,parallelMate H m b) := by
  obtain ⟨φ,σ,hφ⟩ := hport a b
  have hh := hw φ σ s(a,parallelMate H m a)
  change w s(parallelPortPermutation H m φ σ a,parallelPortPermutation H m φ σ (parallelMate H m a)) = w s(a,parallelMate H m a) at hh
  rw [parallelPortPermutation_mate,hφ] at hh
  exact hh.symm

/-- Every internal off-diagonal weight attained in one clique is attained
in every other nonempty clique. In particular minimum and maximum values
are shared, rather than separately postulated for each port fibre. -/
theorem transfer_local_weight_of_arcTransitive
    (hport : ∀ a b : ParallelPort H m, ∃ (φ : H ≃g H) (σ : Equiv.Perm (Fin m)), parallelPortPermutation H m φ σ a = b)
    (w : Sym2 (ParallelPort H m) → ℝ)
    (hw : ∀ (φ : H ≃g H) (σ : Equiv.Perm (Fin m)) (e : Sym2 (ParallelPort H m)),
      w (e.map (parallelCliqueTruncationAutomorphism H m φ σ)) = w e)
    {v z : V} (x y : Fibre H m v) (hne : x ≠ y) (target : Fibre H m z) :
    ∃ b c : Fibre H m z, b ≠ c ∧
      fibreWeight H m w z s(b,c) = fibreWeight H m w v s(x,y) := by
  obtain ⟨φ,σ,hφ⟩ := hport x.val target.val
  have hv : φ v = z := by
    have hh := congrArg (fun a : ParallelPort H m => a.1.fst) hφ
    change φ x.val.1.fst = target.val.1.fst at hh
    simpa only [x.property,target.property] using hh
  subst z
  exact ⟨fibreEquiv H m φ σ v x,fibreEquiv H m φ σ v y,
    (fibreEquiv H m φ σ v).injective.ne hne,fibre_weight_equiv H m w hw φ σ v x y⟩

variable [Fintype V] [DecidableEq V] [DecidableRel H.Adj]

theorem fibre_row_equiv (w : Sym2 (ParallelPort H m) → ℝ)
    (hw : ∀ (φ : H ≃g H) (σ : Equiv.Perm (Fin m)) (e : Sym2 (ParallelPort H m)),
      w (e.map (parallelCliqueTruncationAutomorphism H m φ σ)) = w e)
    (φ : H ≃g H) (σ : Equiv.Perm (Fin m)) (v : V) (x : Fibre H m v) :
    IntrinsicTwoValueGain.rowWeight (fibreWeight H m w (φ v)) (fibreEquiv H m φ σ v x) =
      IntrinsicTwoValueGain.rowWeight (fibreWeight H m w v) x := by
  have he : pullbackWeight (fibreEquiv H m φ σ v) (fibreWeight H m w (φ v)) =
      fibreWeight H m w v := by
    funext e
    induction e using Sym2.ind with
    | _ a b => exact fibre_weight_equiv H m w hw φ σ v a b
  have hh := rowWeight_pullback (fibreEquiv H m φ σ v) (fibreWeight H m w (φ v)) x
  rw [he] at hh
  exact hh.symm

/-- One common row sum is forced on all ports of all cliques by the
base arc action. It is not an independent regularity assumption. -/
theorem all_fibre_rows_eq_of_arcTransitive
    (hport : ∀ a b : ParallelPort H m, ∃ (φ : H ≃g H) (σ : Equiv.Perm (Fin m)), parallelPortPermutation H m φ σ a = b)
    (w : Sym2 (ParallelPort H m) → ℝ)
    (hw : ∀ (φ : H ≃g H) (σ : Equiv.Perm (Fin m)) (e : Sym2 (ParallelPort H m)),
      w (e.map (parallelCliqueTruncationAutomorphism H m φ σ)) = w e)
    {v z : V} (x : Fibre H m v) (y : Fibre H m z) :
    IntrinsicTwoValueGain.rowWeight (fibreWeight H m w v) x =
      IntrinsicTwoValueGain.rowWeight (fibreWeight H m w z) y := by
  obtain ⟨φ,σ,hφ⟩ := hport x.val y.val
  have hv : φ v = z := by
    have hh := congrArg (fun a : ParallelPort H m => a.1.fst) hφ
    change φ x.val.1.fst = y.val.1.fst at hh
    simpa only [x.property,y.property] using hh
  subst z
  have he : fibreEquiv H m φ σ v x = y := Subtype.ext hφ
  calc
    _ = IntrinsicTwoValueGain.rowWeight (fibreWeight H m w (φ v))
        (fibreEquiv H m φ σ v x) := (fibre_row_equiv H m w hw φ σ v x).symm
    _ = _ := by rw [he]

end GillibertFairTraversal.ParallelTruncationFibreAction

#print axioms GillibertFairTraversal.ParallelTruncationFibreAction.local_weightTransitive_of_arcTransitive
#print axioms GillibertFairTraversal.ParallelTruncationFibreAction.external_weight_eq_of_arcTransitive
#print axioms GillibertFairTraversal.ParallelTruncationFibreAction.transfer_local_weight_of_arcTransitive
#print axioms GillibertFairTraversal.ParallelTruncationFibreAction.all_fibre_rows_eq_of_arcTransitive
