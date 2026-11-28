import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega

/-! SOURCE ONLY. Explicit rational mixing for two nonnegative 2-by-2
matrices with a common row sum. No graph, HP, linear-programming solver,
real separator, or fixed-point theorem is assumed. -/
namespace GillibertFairTraversal.TwoByTwoRationalMix
open scoped BigOperators

def firstMap (m a b p : ℚ) : ℚ :=
  (m-1/2-(a*p+b*(1-p)))/m

theorem firstMap_bounds (m a b p : ℚ) (hm : 0<m)
    (ha0 : 0≤a) (hb0 : 0≤b) (ha : a≤m-1) (hb : b≤m-1)
    (hp0 : 0≤p) (hp1 : p≤1) :
    1/(2*m) ≤ firstMap m a b p ∧ firstMap m a b p ≤ 1-1/(2*m) := by
  have hq0 : 0≤1-p := by linarith
  have hz0 : 0≤a*p+b*(1-p) :=
    add_nonneg (mul_nonneg ha0 hp0) (mul_nonneg hb0 hq0)
  have hz1 : a*p+b*(1-p)≤m-1 := by
    calc
      _ ≤ (m-1)*p+(m-1)*(1-p) :=
        add_le_add (mul_le_mul_of_nonneg_right ha hp0)
          (mul_le_mul_of_nonneg_right hb hq0)
      _ = m-1 := by ring
  have heps : (1/(2*m))*m=1/2 := by
    field_simp [ne_of_gt hm]
  constructor
  · apply (le_div_iff₀ hm).mpr
    rw [heps]
    linarith
  · apply (div_le_iff₀ hm).mpr
    have hh : (1-1/(2*m))*m=m-1/2 := by
      rw [sub_mul,one_mul,heps]
    rw [hh]
    linarith

theorem firstMap_strict (m a b p : ℚ) (hm : 0<m)
    (ha0 : 0≤a) (hb0 : 0≤b) (ha : a≤m-1) (hb : b≤m-1)
    (hp0 : 0≤p) (hp1 : p≤1) :
    0<firstMap m a b p ∧ firstMap m a b p<1 := by
  have h := firstMap_bounds m a b p hm ha0 hb0 ha hb hp0 hp1
  have heps : 0<(1 : ℚ)/(2*m) := div_pos (by norm_num) (mul_pos (by norm_num) hm)
  constructor <;> linarith

theorem firstMap_composition_affine (m a b c d p : ℚ) :
    firstMap m a b (firstMap m c d p)=
      (1-p)*firstMap m a b (firstMap m c d 0)+
        p*firstMap m a b (firstMap m c d 1) := by
  unfold firstMap
  ring

/-- The fixed point is literally u/(1-v+u), a rational number. -/
theorem positive_affine_fixed_point (u v : ℚ) (hu : 0<u) (hv : v<1) :
    ∃ p : ℚ, 0<p ∧ p<1 ∧ (1-p)*u+p*v=p := by
  have hden : 0<1-v+u := by linarith
  refine ⟨u/(1-v+u),div_pos hu hden,?_,?_⟩
  · apply (div_lt_iff₀ hden).mpr
    linarith
  · field_simp [ne_of_gt hden]
    ring

theorem rational_row_data (m : ℕ) (hm : 2≤m)
    (Z : Fin 2 → Fin 2 → ℕ) (hZ : ∀r,Z r 0+Z r 1=m-1) :
    (∀r,(Z r 0 : ℚ)+(Z r 1 : ℚ)=(m : ℚ)-1) ∧
      (∀r c,(0 : ℚ)≤(Z r c : ℚ) ∧ (Z r c : ℚ)≤(m : ℚ)-1) := by
  have hm1 : 1≤m := by omega
  have hrow (r : Fin 2) : (Z r 0 : ℚ)+(Z r 1 : ℚ)=(m : ℚ)-1 := by
    have hh := congrArg (fun x : ℕ => (x : ℚ)) (hZ r)
    simpa only [Nat.cast_add,Nat.cast_sub hm1,Nat.cast_one] using hh
  refine ⟨hrow,?_⟩
  intro r c
  have ha : (0 : ℚ)≤(Z r 0 : ℚ) := Nat.cast_nonneg _
  have hb : (0 : ℚ)≤(Z r 1 : ℚ) := Nat.cast_nonneg _
  have hr := hrow r
  fin_cases c
  · change (0 : ℚ)≤(Z r 0 : ℚ) ∧ (Z r 0 : ℚ)≤(m : ℚ)-1
    constructor <;> linarith
  · change (0 : ℚ)≤(Z r 1 : ℚ) ∧ (Z r 1 : ℚ)≤(m : ℚ)-1
    constructor <;> linarith

/-- Actual positive rational distributions, constructed from the matrices.
Y and X are transposed only by their explicit finite-column sums. -/
theorem exists_positive_two_by_two_mix
    (m : ℕ) (hm : 2≤m) (X Y : Fin 2 → Fin 2 → ℕ)
    (hX : ∀r,X r 0+X r 1=m-1) (hY : ∀r,Y r 0+Y r 1=m-1) :
    ∃ o i : Fin 2 → ℚ,
      (∀c,0<o c) ∧ (∀c,0<i c) ∧
      (∑c,o c)=1 ∧ (∑c,i c)=1 ∧
      (∀c,(m : ℚ)*o c+∑r,(Y r c : ℚ)*i r=(m : ℚ)-1/2) ∧
      (∀c,(m : ℚ)*i c+∑r,(X r c : ℚ)*o r=(m : ℚ)-1/2) := by
  have hmpos : (0 : ℚ)<(m : ℚ) := by exact_mod_cast (show 0<m by omega)
  have hmne : (m : ℚ)≠0 := ne_of_gt hmpos
  obtain ⟨hXR,hXB⟩ := rational_row_data m hm X hX
  obtain ⟨hYR,hYB⟩ := rational_row_data m hm Y hY
  let g (p : ℚ) := firstMap (m : ℚ) (X 0 0 : ℚ) (X 1 0 : ℚ) p
  let f (p : ℚ) := firstMap (m : ℚ) (Y 0 0 : ℚ) (Y 1 0 : ℚ) p
  have hg (p : ℚ) (hp0 : 0≤p) (hp1 : p≤1) : 0<g p ∧ g p<1 :=
    firstMap_strict _ _ _ _ hmpos (hXB 0 0).1 (hXB 1 0).1
      (hXB 0 0).2 (hXB 1 0).2 hp0 hp1
  have hf (p : ℚ) (hp0 : 0≤p) (hp1 : p≤1) : 0<f p ∧ f p<1 :=
    firstMap_strict _ _ _ _ hmpos (hYB 0 0).1 (hYB 1 0).1
      (hYB 0 0).2 (hYB 1 0).2 hp0 hp1
  let u := f (g 0)
  let v := f (g 1)
  have hg0 := hg 0 (by norm_num) (by norm_num)
  have hg1 := hg 1 (by norm_num) (by norm_num)
  have hu : 0<u := (hf (g 0) (le_of_lt hg0.1) (le_of_lt hg0.2)).1
  have hv : v<1 := (hf (g 1) (le_of_lt hg1.1) (le_of_lt hg1.2)).2
  obtain ⟨o₀,ho0,ho1,hfix⟩ := positive_affine_fixed_point u v hu hv
  let i₀ := g o₀
  have hi := hg o₀ (le_of_lt ho0) (le_of_lt ho1)
  have hfg : f i₀=o₀ := by
    calc
      _ = (1-o₀)*u+o₀*v := firstMap_composition_affine _ _ _ _ _ _
      _ = o₀ := hfix
  have hx0 : (m : ℚ)*i₀+((X 0 0 : ℚ)*o₀+(X 1 0 : ℚ)*(1-o₀))=(m : ℚ)-1/2 := by
    have hh : (m : ℚ)-1/2-((X 0 0 : ℚ)*o₀+(X 1 0 : ℚ)*(1-o₀))=i₀*(m : ℚ) :=
      (div_eq_iff hmne).mp (show firstMap (m : ℚ) (X 0 0 : ℚ) (X 1 0 : ℚ) o₀=i₀ from rfl)
    nlinarith
  have hy0 : (m : ℚ)*o₀+((Y 0 0 : ℚ)*i₀+(Y 1 0 : ℚ)*(1-i₀))=(m : ℚ)-1/2 := by
    have hh : (m : ℚ)-1/2-((Y 0 0 : ℚ)*i₀+(Y 1 0 : ℚ)*(1-i₀))=o₀*(m : ℚ) :=
      (div_eq_iff hmne).mp hfg
    nlinarith
  have hx1 : (m : ℚ)*(1-i₀)+((X 0 1 : ℚ)*o₀+(X 1 1 : ℚ)*(1-o₀))=(m : ℚ)-1/2 := by
    have h0 : (X 0 1 : ℚ)=(m : ℚ)-1-(X 0 0 : ℚ) := by linarith [hXR 0]
    have h1 : (X 1 1 : ℚ)=(m : ℚ)-1-(X 1 0 : ℚ) := by linarith [hXR 1]
    rw [h0,h1]
    nlinarith [hx0]
  have hy1 : (m : ℚ)*(1-o₀)+((Y 0 1 : ℚ)*i₀+(Y 1 1 : ℚ)*(1-i₀))=(m : ℚ)-1/2 := by
    have h0 : (Y 0 1 : ℚ)=(m : ℚ)-1-(Y 0 0 : ℚ) := by linarith [hYR 0]
    have h1 : (Y 1 1 : ℚ)=(m : ℚ)-1-(Y 1 0 : ℚ) := by linarith [hYR 1]
    rw [h0,h1]
    nlinarith [hy0]
  let o : Fin 2 → ℚ := fun c => if c=0 then o₀ else 1-o₀
  let i : Fin 2 → ℚ := fun c => if c=0 then i₀ else 1-i₀
  refine ⟨o,i,?_,?_,?_,?_,?_,?_⟩
  · intro c; fin_cases c
    · simpa [o] using ho0
    · simpa [o] using (sub_pos.mpr ho1)
  · intro c; fin_cases c
    · simpa [i] using hi.1
    · simpa [i] using (sub_pos.mpr hi.2)
  · simp [o,Fin.sum_univ_two]
  · simp [i,Fin.sum_univ_two]
  · intro c; fin_cases c
    · simpa [o,i,Fin.sum_univ_two] using hy0
    · simpa [o,i,Fin.sum_univ_two] using hy1
  · intro c; fin_cases c
    · simpa [o,i,Fin.sum_univ_two] using hx0
    · simpa [o,i,Fin.sum_univ_two] using hx1

theorem exists_positive_four_weight_mix
    (m : ℕ) (hm : 2≤m) (X Y : Fin 2 → Fin 2 → ℕ)
    (hX : ∀r,X r 0+X r 1=m-1) (hY : ∀r,Y r 0+Y r 1=m-1) :
    ∃ o₀ o₁ i₀ i₁ : ℚ,
      0<o₀ ∧ 0<o₁ ∧ 0<i₀ ∧ 0<i₁ ∧ o₀+o₁=1 ∧ i₀+i₁=1 ∧
      (m : ℚ)*o₀+(Y 0 0 : ℚ)*i₀+(Y 1 0 : ℚ)*i₁=(m : ℚ)-1/2 ∧
      (m : ℚ)*o₁+(Y 0 1 : ℚ)*i₀+(Y 1 1 : ℚ)*i₁=(m : ℚ)-1/2 ∧
      (m : ℚ)*i₀+(X 0 0 : ℚ)*o₀+(X 1 0 : ℚ)*o₁=(m : ℚ)-1/2 ∧
      (m : ℚ)*i₁+(X 0 1 : ℚ)*o₀+(X 1 1 : ℚ)*o₁=(m : ℚ)-1/2 := by
  obtain ⟨o,i,ho,hi,hoSum,hiSum,hYmix,hXmix⟩ :=
    exists_positive_two_by_two_mix m hm X Y hX hY
  refine ⟨o 0,o 1,i 0,i 1,ho 0,ho 1,hi 0,hi 1,?_,?_,?_,?_,?_,?_⟩
  · simpa only [Fin.sum_univ_two] using hoSum
  · simpa only [Fin.sum_univ_two] using hiSum
  · simpa only [Fin.sum_univ_two,add_assoc] using hYmix 0
  · simpa only [Fin.sum_univ_two,add_assoc] using hYmix 1
  · simpa only [Fin.sum_univ_two,add_assoc] using hXmix 0
  · simpa only [Fin.sum_univ_two,add_assoc] using hXmix 1

#print axioms positive_affine_fixed_point
#print axioms exists_positive_two_by_two_mix
#print axioms exists_positive_four_weight_mix
end GillibertFairTraversal.TwoByTwoRationalMix
