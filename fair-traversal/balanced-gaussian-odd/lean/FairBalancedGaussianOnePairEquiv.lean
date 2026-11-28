import FairBalancedGaussianOnePairSeparation

/-! SOURCE ONLY. Actual equivalence with no partition or injectivity premise. -/
namespace GillibertFairTraversal.BalancedGaussianOne

def signedA (T d q : ℕ) (b : Bool) : ℤ :=
  if b then intPairCount T-1-coordA T d q else coordA T d q
def signedB (T d q : ℕ) (b : Bool) : ℤ :=
  if b then intPairCount T-1-coordB T d q else coordB T d q

theorem signedA_unique (T : ℕ) (hT : 0 < T) (d e : Fin T)
    (q : Fin (2*d.val+2)) (r : Fin (2*e.val+2)) (b c : Bool)
    (he : signedA T d.val q.val b=signedA T e.val r.val c) :
    d=e ∧ q.val=r.val ∧ b=c := by
  cases b <;> cases c
  · obtain ⟨hd,hq⟩ := coordA_unique T hT d e q r he
    exact ⟨hd,hq,rfl⟩
  · exact (coordA_complementA_ne T hT d e q r he).elim
  · have hh : coordA T e.val r.val=intPairCount T-1-coordA T d.val q.val := he.symm
    exact (coordA_complementA_ne T hT e d r q hh).elim
  · have hh : coordA T d.val q.val=coordA T e.val r.val := by
      dsimp [signedA] at he
      omega
    obtain ⟨hd,hq⟩ := coordA_unique T hT d e q r hh
    exact ⟨hd,hq,rfl⟩

theorem signedB_unique (T : ℕ) (hT : 0 < T) (d e : Fin T)
    (q : Fin (2*d.val+1)) (r : Fin (2*e.val+1)) (b c : Bool)
    (he : signedB T d.val q.val b=signedB T e.val r.val c) :
    d=e ∧ q.val=r.val ∧ b=c := by
  cases b <;> cases c
  · obtain ⟨hd,hq⟩ := coordB_unique T hT d e q r he
    exact ⟨hd,hq,rfl⟩
  · exact (coordB_complementB_ne T hT d e q r he).elim
  · have hh : coordB T e.val r.val=intPairCount T-1-coordB T d.val q.val := he.symm
    exact (coordB_complementB_ne T hT e d r q hh).elim
  · have hh : coordB T d.val q.val=coordB T e.val r.val := by
      dsimp [signedB] at he
      omega
    obtain ⟨hd,hq⟩ := coordB_unique T hT d e q r hh
    exact ⟨hd,hq,rfl⟩

theorem signedA_ne_signedB (T : ℕ) (hT : 0 < T) (d e : Fin T)
    (q : Fin (2*d.val+2)) (r : Fin (2*e.val+1)) (b c : Bool) :
    signedA T d.val q.val b ≠ signedB T e.val r.val c := by
  intro he
  cases b <;> cases c
  · exact coordA_coordB_ne T hT d e q r he
  · exact coordA_complementB_ne T hT d e q r he
  · have hh : coordA T d.val q.val=intPairCount T-1-coordB T e.val r.val := by
      dsimp [signedA,signedB] at he
      omega
    exact coordA_complementB_ne T hT d e q r hh
  · have hh : coordA T d.val q.val=coordB T e.val r.val := by
      dsimp [signedA,signedB] at he
      omega
    exact coordA_coordB_ne T hT d e q r hh

theorem signedPairCoord_injective (T : ℕ) (hT : 0 < T) :
    Function.Injective (signedPairCoord T) := by
  rintro ⟨d,qd,b⟩ ⟨e,qe,c⟩ he
  cases qd with
  | inl q =>
    cases qe with
    | inl r =>
      change signedA T d.val q.val b=signedA T e.val r.val c at he
      obtain ⟨hde,hqr,hbc⟩ := signedA_unique T hT d e q r b c he
      subst e
      have hqr' : q=r := Fin.ext hqr
      subst r
      subst c
      rfl
    | inr r =>
      exact (signedA_ne_signedB T hT d e q r b c he).elim
  | inr q =>
    cases qe with
    | inl r =>
      exact (signedA_ne_signedB T hT e d r q c b he.symm).elim
    | inr r =>
      change signedB T d.val q.val b=signedB T e.val r.val c at he
      obtain ⟨hde,hqr,hbc⟩ := signedB_unique T hT d e q r b c he
      subst e
      have hqr' : q=r := Fin.ext hqr
      subst r
      subst c
      rfl

theorem pairMap_injective (T : ℕ) (hT : 0 < T) :
    Function.Injective (pairMap T hT) := by
  intro i j he
  apply signedPairCoord_injective T hT
  have hh := congrArg (fun x : Fin (pairCount T) => (x.val:ℤ)) he
  have hi := signedPairCoord_bounds T hT i
  have hj := signedPairCoord_bounds T hT j
  simp only [pairMap_val,Int.toNat_of_nonneg hi.1,Int.toNat_of_nonneg hj.1] at hh
  exact hh

noncomputable def pairEquiv (T : ℕ) (hT : 0 < T) : PairIndex T ≃ Fin (pairCount T) :=
  Equiv.ofBijective (pairMap T hT)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨pairMap_injective T hT,by
        simpa only [Fintype.card_fin] using pairIndex_card T⟩)

@[simp] theorem pairEquiv_apply (T : ℕ) (hT : 0 < T) (i : PairIndex T) :
    pairEquiv T hT i=pairMap T hT i := rfl

#print axioms signedPairCoord_injective
#print axioms pairMap_injective
#print axioms pairEquiv
end GillibertFairTraversal.BalancedGaussianOne
