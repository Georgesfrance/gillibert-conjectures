import FairBalancedGaussianOnePairCoordinates
import FairBalancedGaussianPairSeparation

/-! SOURCE ONLY, separate K=4T+1 branch. The two generic integer
arithmetic helpers are reused; the actual ranges/collisions are new. -/
namespace GillibertFairTraversal.BalancedGaussianOne

theorem coordA_coordB_ne (T : ℕ) (hT : 0 < T) (d e : Fin T)
    (q : Fin (2*d.val+2)) (r : Fin (2*e.val+1)) :
    coordA T d.val q.val ≠ coordB T e.val r.val := by
  intro he
  have ht : (0:ℤ) < T := by exact_mod_cast hT
  have hd : (d.val:ℤ) < T := by exact_mod_cast d.isLt
  have he' : (e.val:ℤ) < T := by exact_mod_cast e.isLt
  have hq : (q.val:ℤ) ≤ 2*(d.val:ℤ)+1 := by
    have hh : q.val ≤ 2*d.val+1 := by omega
    exact_mod_cast hh
  have hr : (r.val:ℤ) ≤ 2*(e.val:ℤ) := by
    have hh : r.val ≤ 2*e.val := by omega
    exact_mod_cast hh
  have hmul : 2*(T:ℤ)*((q.val:ℤ)-r.val)=1+(d.val:ℤ)+e.val-q.val := by
    dsimp [coordA,coordB] at he
    nlinarith
  have hh := BalancedGaussian.small_integer_multiple (2*(T:ℤ)) ((q.val:ℤ)-r.val)
    (1+(d.val:ℤ)+e.val-q.val) (by omega) hmul (by omega) (by omega)
  omega

theorem coordA_complementB_ne (T : ℕ) (hT : 0 < T) (d e : Fin T)
    (q : Fin (2*d.val+2)) (r : Fin (2*e.val+1)) :
    coordA T d.val q.val ≠ intPairCount T-1-coordB T e.val r.val := by
  intro he
  have ht : (0:ℤ) < T := by exact_mod_cast hT
  have hd : (d.val:ℤ) < T := by exact_mod_cast d.isLt
  have he' : (e.val:ℤ) < T := by exact_mod_cast e.isLt
  have hq : (q.val:ℤ) ≤ 2*(d.val:ℤ)+1 := by
    have hh : q.val ≤ 2*d.val+1 := by omega
    exact_mod_cast hh
  have hr : (r.val:ℤ) ≤ 2*(e.val:ℤ) := by
    have hh : r.val ≤ 2*e.val := by omega
    exact_mod_cast hh
  have hmul : 2*(T:ℤ)*((q.val:ℤ)+r.val+1-(2*T+1))=
      (d.val:ℤ)-e.val-q.val := by
    dsimp [coordA,coordB,intPairCount] at he
    nlinarith
  have hh := BalancedGaussian.small_integer_multiple (2*(T:ℤ))
    ((q.val:ℤ)+r.val+1-(2*T+1)) ((d.val:ℤ)-e.val-q.val)
    (by omega) hmul (by omega) (by omega)
  omega

theorem coordA_unique (T : ℕ) (hT : 0 < T) (d e : Fin T)
    (q : Fin (2*d.val+2)) (r : Fin (2*e.val+2))
    (he : coordA T d.val q.val=coordA T e.val r.val) :
    d=e ∧ q.val=r.val := by
  have ht : (0:ℤ) < T := by exact_mod_cast hT
  have hd : (d.val:ℤ) < T := by exact_mod_cast d.isLt
  have he' : (e.val:ℤ) < T := by exact_mod_cast e.isLt
  have hh := BalancedGaussian.bounded_radix_unique (2*(T:ℤ)+1) ((T:ℤ)-1-d.val)
    ((T:ℤ)-1-e.val) q.val r.val (by omega) (by omega) (by omega)
    (by omega) (by omega) he
  exact ⟨Fin.ext (by omega),by omega⟩

theorem coordB_unique (T : ℕ) (hT : 0 < T) (d e : Fin T)
    (q : Fin (2*d.val+1)) (r : Fin (2*e.val+1))
    (he : coordB T d.val q.val=coordB T e.val r.val) :
    d=e ∧ q.val=r.val := by
  have ht : (0:ℤ) < T := by exact_mod_cast hT
  have hd : (d.val:ℤ) < T := by exact_mod_cast d.isLt
  have he' : (e.val:ℤ) < T := by exact_mod_cast e.isLt
  have hh := BalancedGaussian.bounded_radix_unique (2*(T:ℤ)) ((T:ℤ)+d.val)
    ((T:ℤ)+e.val) q.val r.val (by omega) (by omega) (by omega)
    (by omega) (by omega) he
  exact ⟨Fin.ext (by omega),by omega⟩

theorem coordA_complementA_ne (T : ℕ) (hT : 0 < T) (d e : Fin T)
    (q : Fin (2*d.val+2)) (r : Fin (2*e.val+2)) :
    coordA T d.val q.val ≠ intPairCount T-1-coordA T e.val r.val := by
  intro he
  have ht : (0:ℤ) < T := by exact_mod_cast hT
  have hd : (d.val:ℤ) < T := by exact_mod_cast d.isLt
  have he' : (e.val:ℤ) < T := by exact_mod_cast e.isLt
  have hrepr : intPairCount T-1-coordA T e.val r.val =
      ((T:ℤ)+1+e.val)+(2*T+1)*(2*T-1-(r.val:ℤ)) := by
    dsimp [intPairCount,coordA]
    ring
  rw [hrepr] at he
  have hh := BalancedGaussian.bounded_radix_unique (2*(T:ℤ)+1) ((T:ℤ)-1-d.val)
    ((T:ℤ)+1+e.val) q.val (2*T-1-(r.val:ℤ))
    (by omega) (by omega) (by omega) (by omega) (by omega) he
  omega

theorem coordB_complementB_ne (T : ℕ) (hT : 0 < T) (d e : Fin T)
    (q : Fin (2*d.val+1)) (r : Fin (2*e.val+1)) :
    coordB T d.val q.val ≠ intPairCount T-1-coordB T e.val r.val := by
  intro he
  have ht : (0:ℤ) < T := by exact_mod_cast hT
  have hd : (d.val:ℤ) < T := by exact_mod_cast d.isLt
  have he' : (e.val:ℤ) < T := by exact_mod_cast e.isLt
  have hrepr : intPairCount T-1-coordB T e.val r.val =
      ((T:ℤ)-1-e.val)+2*T*(2*T-(r.val:ℤ)) := by
    dsimp [intPairCount,coordB]
    ring
  rw [hrepr] at he
  have hh := BalancedGaussian.bounded_radix_unique (2*(T:ℤ)) ((T:ℤ)+d.val)
    ((T:ℤ)-1-e.val) q.val (2*T-(r.val:ℤ))
    (by omega) (by omega) (by omega) (by omega) (by omega) he
  omega

#print axioms coordA_coordB_ne
#print axioms coordA_complementB_ne
#print axioms coordA_unique
#print axioms coordB_unique
#print axioms coordA_complementA_ne
#print axioms coordB_complementB_ne
end GillibertFairTraversal.BalancedGaussianOne
