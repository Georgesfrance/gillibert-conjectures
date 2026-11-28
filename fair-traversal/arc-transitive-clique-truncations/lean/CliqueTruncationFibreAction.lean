import CliqueTruncationAutomorphisms
import CliqueTruncationWeightedPorts

/-!
Verified: derive local transitivity of the actual port weights from
genuine arc-transitivity of the base and invariance of ambient weights.
No local WeightTransitive hypothesis is supplied to the final lemma.
-/

namespace GillibertFairTraversal.TruncationFibreAction

open SimpleGraph WeightedTruncationPorts
open CompleteWeightReindexing InvariantThresholds

variable {V : Type} (H : SimpleGraph V)

/-- An automorphism sends the complete port fibre at v to that at phi(v). -/
def fibreEquiv (φ : H ≃g H) (v : V) : Fibre H v ≃ Fibre H (φ v) where
  toFun a := ⟨dartAutomorphism H φ a.val, by
    change φ a.val.fst = φ v
    rw [a.property]⟩
  invFun a := ⟨dartAutomorphism H φ.symm a.val, by
    change φ.symm a.val.fst = v
    rw [a.property,φ.symm_apply_apply]⟩
  left_inv a := by
    apply Subtype.ext
    exact (dartAutomorphism H φ).left_inv a.val
  right_inv a := by
    apply Subtype.ext
    exact (dartAutomorphism H φ).right_inv a.val

/-- The genuine stabilizer of a base vertex acts on its ports. -/
def fibreStabilizerEquiv (φ : H ≃g H) (v : V) (hv : φ v = v) :
    Equiv.Perm (Fibre H v) where
  toFun a := ⟨dartAutomorphism H φ a.val, by
    change φ a.val.fst = v
    rw [a.property,hv]⟩
  invFun a := ⟨dartAutomorphism H φ.symm a.val, by
    change φ.symm a.val.fst = v
    rw [a.property]
    apply φ.injective
    simpa only [φ.apply_symm_apply] using hv.symm⟩
  left_inv a := by
    apply Subtype.ext
    exact (dartAutomorphism H φ).left_inv a.val
  right_inv a := by
    apply Subtype.ext
    exact (dartAutomorphism H φ).right_inv a.val

theorem fibre_weight_equiv (w : Sym2 H.Dart → ℝ)
    (hw : ∀ (φ : H ≃g H) (e : Sym2 H.Dart),
      w (e.map (cliqueTruncationAutomorphism H φ)) = w e)
    (φ : H ≃g H) (v : V) (x y : Fibre H v) :
    fibreWeight H w (φ v) s(fibreEquiv H φ v x,fibreEquiv H φ v y) =
      fibreWeight H w v s(x,y) := by
  exact hw φ s(x.val,y.val)

/-- Arc-transitivity and invariant ambient weights imply the intrinsic
weighted transitivity needed by the certified local free-gain theorem. -/
theorem local_weightTransitive_of_arcTransitive
    (harc : ∀ a b : H.Dart, ∃ φ : H ≃g H, dartAutomorphism H φ a = b)
    (w : Sym2 H.Dart → ℝ)
    (hw : ∀ (φ : H ≃g H) (e : Sym2 H.Dart),
      w (e.map (cliqueTruncationAutomorphism H φ)) = w e)
    (v : V) : WeightTransitive (fibreWeight H w v) := by
  intro x y
  obtain ⟨φ,hφ⟩ := harc x.val y.val
  have hv : φ v = v := by
    have hh := congrArg (fun a : H.Dart => a.fst) hφ
    change φ x.val.fst = y.val.fst at hh
    simpa only [x.property,y.property] using hh
  let e := fibreStabilizerEquiv H φ v hv
  refine ⟨e, ?_, ?_⟩
  · apply Subtype.ext
    exact hφ
  · intro a b _
    exact hw φ s(a.val,b.val)

/-- External weights form one genuine orbit already under base arcs. -/
theorem external_weight_eq_of_arcTransitive
    (harc : ∀ a b : H.Dart, ∃ φ : H ≃g H, dartAutomorphism H φ a = b)
    (w : Sym2 H.Dart → ℝ)
    (hw : ∀ (φ : H ≃g H) (e : Sym2 H.Dart),
      w (e.map (cliqueTruncationAutomorphism H φ)) = w e)
    (a b : H.Dart) : w s(a,a.symm) = w s(b,b.symm) := by
  obtain ⟨φ,hφ⟩ := harc a b
  have hh := hw φ s(a,a.symm)
  change w s(dartAutomorphism H φ a,dartAutomorphism H φ a.symm) = w s(a,a.symm) at hh
  rw [dartAutomorphism_symm,hφ] at hh
  exact hh.symm

/-- Every internal off-diagonal weight attained in one clique is attained
in every other nonempty clique. In particular minimum and maximum values
are shared, rather than separately postulated for each port fibre. -/
theorem transfer_local_weight_of_arcTransitive
    (harc : ∀ a b : H.Dart, ∃ φ : H ≃g H, dartAutomorphism H φ a = b)
    (w : Sym2 H.Dart → ℝ)
    (hw : ∀ (φ : H ≃g H) (e : Sym2 H.Dart),
      w (e.map (cliqueTruncationAutomorphism H φ)) = w e)
    {v z : V} (x y : Fibre H v) (hne : x ≠ y) (target : Fibre H z) :
    ∃ b c : Fibre H z, b ≠ c ∧
      fibreWeight H w z s(b,c) = fibreWeight H w v s(x,y) := by
  obtain ⟨φ,hφ⟩ := harc x.val target.val
  have hv : φ v = z := by
    have hh := congrArg (fun a : H.Dart => a.fst) hφ
    change φ x.val.fst = target.val.fst at hh
    simpa only [x.property,target.property] using hh
  subst z
  exact ⟨fibreEquiv H φ v x,fibreEquiv H φ v y,
    (fibreEquiv H φ v).injective.ne hne,fibre_weight_equiv H w hw φ v x y⟩

variable [Fintype V] [DecidableEq V] [DecidableRel H.Adj]

theorem fibre_row_equiv (w : Sym2 H.Dart → ℝ)
    (hw : ∀ (φ : H ≃g H) (e : Sym2 H.Dart),
      w (e.map (cliqueTruncationAutomorphism H φ)) = w e)
    (φ : H ≃g H) (v : V) (x : Fibre H v) :
    IntrinsicTwoValueGain.rowWeight (fibreWeight H w (φ v)) (fibreEquiv H φ v x) =
      IntrinsicTwoValueGain.rowWeight (fibreWeight H w v) x := by
  have he : pullbackWeight (fibreEquiv H φ v) (fibreWeight H w (φ v)) =
      fibreWeight H w v := by
    funext e
    induction e using Sym2.ind with
    | _ a b => exact fibre_weight_equiv H w hw φ v a b
  have hh := rowWeight_pullback (fibreEquiv H φ v) (fibreWeight H w (φ v)) x
  rw [he] at hh
  exact hh.symm

/-- One common row sum is forced on all ports of all cliques by the
base arc action. It is not an independent regularity assumption. -/
theorem all_fibre_rows_eq_of_arcTransitive
    (harc : ∀ a b : H.Dart, ∃ φ : H ≃g H, dartAutomorphism H φ a = b)
    (w : Sym2 H.Dart → ℝ)
    (hw : ∀ (φ : H ≃g H) (e : Sym2 H.Dart),
      w (e.map (cliqueTruncationAutomorphism H φ)) = w e)
    {v z : V} (x : Fibre H v) (y : Fibre H z) :
    IntrinsicTwoValueGain.rowWeight (fibreWeight H w v) x =
      IntrinsicTwoValueGain.rowWeight (fibreWeight H w z) y := by
  obtain ⟨φ,hφ⟩ := harc x.val y.val
  have hv : φ v = z := by
    have hh := congrArg (fun a : H.Dart => a.fst) hφ
    change φ x.val.fst = y.val.fst at hh
    simpa only [x.property,y.property] using hh
  subst z
  have he : fibreEquiv H φ v x = y := Subtype.ext hφ
  calc
    _ = IntrinsicTwoValueGain.rowWeight (fibreWeight H w (φ v))
        (fibreEquiv H φ v x) := (fibre_row_equiv H w hw φ v x).symm
    _ = _ := by rw [he]

end GillibertFairTraversal.TruncationFibreAction

#print axioms GillibertFairTraversal.TruncationFibreAction.local_weightTransitive_of_arcTransitive
#print axioms GillibertFairTraversal.TruncationFibreAction.external_weight_eq_of_arcTransitive
#print axioms GillibertFairTraversal.TruncationFibreAction.transfer_local_weight_of_arcTransitive
#print axioms GillibertFairTraversal.TruncationFibreAction.all_fibre_rows_eq_of_arcTransitive
