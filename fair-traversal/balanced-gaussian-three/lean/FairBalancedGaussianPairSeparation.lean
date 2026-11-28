import FairBalancedGaussianPairCardinality

/-! SOURCE ONLY. Separation of the four actual integer-coordinate ranges. -/
namespace GillibertFairTraversal.BalancedGaussian

theorem small_integer_multiple (M z w : ℤ) (hM : 0 < M)
    (he : M*z=w) (hw₀ : -M < w) (hw₁ : w < M) : z=0 ∧ w=0 := by
  have hz : z=0 := by
    by_contra hz
    have hc : z ≤ -1 ∨ 1 ≤ z := by omega
    rcases hc with hc | hc
    · have hh := mul_le_mul_of_nonneg_left hc (le_of_lt hM)
      nlinarith
    · have hh := mul_le_mul_of_nonneg_left hc (le_of_lt hM)
      nlinarith
  exact ⟨hz,by simpa [hz] using he.symm⟩

theorem bounded_radix_unique (M a b q r : ℤ) (hM : 0 < M)
    (ha₀ : 0 ≤ a) (ha₁ : a < M) (hb₀ : 0 ≤ b) (hb₁ : b < M)
    (he : a+M*q=b+M*r) : a=b ∧ q=r := by
  have hmul : M*(q-r)=b-a := by nlinarith
  have hh := small_integer_multiple M (q-r) (b-a) hM hmul (by omega) (by omega)
  constructor <;> omega

theorem coordA_coordB_ne (T : ℕ) (hT : 0 < T) (d e : Fin T)
    (q : Fin (2*d.val+1)) (r : Fin (2*e.val)) :
    coordA T d.val q.val ≠ coordB T e.val r.val := by
  intro he
  have ht : (0:ℤ) < T := by exact_mod_cast hT
  have hd : (d.val:ℤ) < T := by exact_mod_cast d.isLt
  have he' : (e.val:ℤ) < T := by exact_mod_cast e.isLt
  have hq : (q.val:ℤ) ≤ 2*(d.val:ℤ) := by
    have hh : q.val ≤ 2*d.val := by omega
    exact_mod_cast hh
  have hr : (r.val:ℤ) < 2*(e.val:ℤ) := by exact_mod_cast r.isLt
  have hmul : (2*(T:ℤ)-1)*((q.val:ℤ)-r.val)=(d.val:ℤ)+e.val-q.val := by
    dsimp [coordA,coordB] at he
    nlinarith
  have hh := small_integer_multiple (2*(T:ℤ)-1) ((q.val:ℤ)-r.val)
    ((d.val:ℤ)+e.val-q.val) (by omega) hmul (by omega) (by omega)
  omega

theorem coordA_complementB_ne (T : ℕ) (hT : 0 < T) (d e : Fin T)
    (q : Fin (2*d.val+1)) (r : Fin (2*e.val)) :
    coordA T d.val q.val ≠ intPairCount T-1-coordB T e.val r.val := by
  intro he
  have ht : (0:ℤ) < T := by exact_mod_cast hT
  have hd : (d.val:ℤ) < T := by exact_mod_cast d.isLt
  have he' : (e.val:ℤ) < T := by exact_mod_cast e.isLt
  have hq : (q.val:ℤ) ≤ 2*(d.val:ℤ) := by
    have hh : q.val ≤ 2*d.val := by omega
    exact_mod_cast hh
  have hr : (r.val:ℤ) < 2*(e.val:ℤ) := by exact_mod_cast r.isLt
  have hmul : (2*(T:ℤ)-1)*((q.val:ℤ)+r.val-(2*T-1))=
      (d.val:ℤ)-e.val-q.val := by
    dsimp [coordA,coordB,intPairCount] at he
    nlinarith
  have hh := small_integer_multiple (2*(T:ℤ)-1)
    ((q.val:ℤ)+r.val-(2*T-1)) ((d.val:ℤ)-e.val-q.val)
    (by omega) hmul (by omega) (by omega)
  omega

theorem coordA_unique (T : ℕ) (hT : 0 < T) (d e : Fin T)
    (q : Fin (2*d.val+1)) (r : Fin (2*e.val+1))
    (he : coordA T d.val q.val=coordA T e.val r.val) :
    d=e ∧ q.val=r.val := by
  have ht : (0:ℤ) < T := by exact_mod_cast hT
  have hd : (d.val:ℤ) < T := by exact_mod_cast d.isLt
  have he' : (e.val:ℤ) < T := by exact_mod_cast e.isLt
  have hh := bounded_radix_unique (2*(T:ℤ)) ((T:ℤ)-1-d.val)
    ((T:ℤ)-1-e.val) q.val r.val (by omega) (by omega) (by omega)
    (by omega) (by omega) he
  exact ⟨Fin.ext (by omega),by omega⟩

theorem coordB_unique (T : ℕ) (hT : 0 < T) (d e : Fin T)
    (q : Fin (2*d.val)) (r : Fin (2*e.val))
    (he : coordB T d.val q.val=coordB T e.val r.val) :
    d=e ∧ q.val=r.val := by
  have ht : (0:ℤ) < T := by exact_mod_cast hT
  have hd : (d.val:ℤ) < T := by exact_mod_cast d.isLt
  have he' : (e.val:ℤ) < T := by exact_mod_cast e.isLt
  have hq := q.isLt
  have hr := r.isLt
  have hdpos : 0 < d.val := by omega
  have hepos : 0 < e.val := by omega
  have hh := bounded_radix_unique (2*(T:ℤ)-1) ((T:ℤ)-1+d.val)
    ((T:ℤ)-1+e.val) q.val r.val (by omega) (by omega) (by omega)
    (by omega) (by omega) he
  exact ⟨Fin.ext (by omega),by omega⟩

theorem coordA_complementA_ne (T : ℕ) (hT : 0 < T) (d e : Fin T)
    (q : Fin (2*d.val+1)) (r : Fin (2*e.val+1)) :
    coordA T d.val q.val ≠ intPairCount T-1-coordA T e.val r.val := by
  intro he
  have ht : (0:ℤ) < T := by exact_mod_cast hT
  have hd : (d.val:ℤ) < T := by exact_mod_cast d.isLt
  have he' : (e.val:ℤ) < T := by exact_mod_cast e.isLt
  have hrepr : intPairCount T-1-coordA T e.val r.val =
      ((T:ℤ)+e.val)+2*T*(2*T-2-(r.val:ℤ)) := by
    dsimp [intPairCount,coordA]
    ring
  rw [hrepr] at he
  have hh := bounded_radix_unique (2*(T:ℤ)) ((T:ℤ)-1-d.val)
    ((T:ℤ)+e.val) q.val (2*T-2-(r.val:ℤ))
    (by omega) (by omega) (by omega) (by omega) (by omega) he
  omega

theorem coordB_complementB_ne (T : ℕ) (hT : 0 < T) (d e : Fin T)
    (q : Fin (2*d.val)) (r : Fin (2*e.val)) :
    coordB T d.val q.val ≠ intPairCount T-1-coordB T e.val r.val := by
  intro he
  have ht : (0:ℤ) < T := by exact_mod_cast hT
  have hd : (d.val:ℤ) < T := by exact_mod_cast d.isLt
  have he' : (e.val:ℤ) < T := by exact_mod_cast e.isLt
  have hq := q.isLt
  have hr := r.isLt
  have hdpos : 0 < d.val := by omega
  have hepos : 0 < e.val := by omega
  have hrepr : intPairCount T-1-coordB T e.val r.val =
      ((T:ℤ)-1-e.val)+(2*T-1)*(2*T-1-(r.val:ℤ)) := by
    dsimp [intPairCount,coordB]
    ring
  rw [hrepr] at he
  have hh := bounded_radix_unique (2*(T:ℤ)-1) ((T:ℤ)-1+d.val)
    ((T:ℤ)-1-e.val) q.val (2*T-1-(r.val:ℤ))
    (by omega) (by omega) (by omega) (by omega) (by omega) he
  omega

#print axioms coordA_coordB_ne
#print axioms coordA_complementB_ne
#print axioms coordA_unique
#print axioms coordB_unique
#print axioms coordA_complementA_ne
#print axioms coordB_complementB_ne
end GillibertFairTraversal.BalancedGaussian
