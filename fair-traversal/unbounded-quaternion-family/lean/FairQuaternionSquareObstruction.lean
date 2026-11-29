import FairPairedPhysicalMathlib
import FairPairedQuaternionOddMultiplesOfThreeCatalogue
import Mathlib.Combinatorics.SimpleGraph.Cayley

namespace GillibertFairTraversal.PairedPhysicalCatalogue
open PairedPrimeRouting

private def root (m : ℕ) (hm : 0 < m) : Physical (2*m) := ⟨origin,by decide,by
  change 0 < 3*(2*m)
  omega⟩

/-- Every non-backtracking length-two colour word from the origin has a
different endpoint, for either residue of the twist and every odd size. -/
theorem two_step_unique (m j : ℕ) (odd : m%2=1) (a b c d : Fin 3)
    (ab : a ≠ b) (cd : c ≠ d)
    (h : step (2*m) j true (step (2*m) j true origin a) b =
      step (2*m) j true (step (2*m) j true origin c) d) : a=c ∧ b=d := by
  have proj := physical_step_projects (q := 2*m) (q₀ := 2) (Nat.dvd_mul_right 2 m)
    (by omega) (by decide) j true true (by simp only [if_true]; omega)
  have eq := congrArg (project 2) h
  simp only [proj] at eq
  have small : ∀ (k : Fin 2) (x y z t : Fin 3), x ≠ y → z ≠ t →
      step 2 k true (step 2 k true (project 2 origin) x) y =
      step 2 k true (step 2 k true (project 2 origin) z) t → x=z ∧ y=t := by decide
  exact small ⟨j%2,Nat.mod_lt _ (by decide)⟩ a b c d ab cd eq

theorem no_square_at_origin (m j : ℕ) (odd : m%2=1) :
    let hm : 0 < m := by omega
    let o := root m hm
    let G := graph m j hm true
    ∀ x y z, G.Adj o x → G.Adj x z → G.Adj o y → G.Adj y z →
      z ≠ o → x = y := by
  intro hm o G x y z hx hxz hy hyz ho
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hxz
  obtain ⟨c,rfl⟩ := hy
  obtain ⟨d,hd⟩ := hyz
  have ab : a ≠ b := by
    rintro rfl
    exact ho (action_involutive m j hm true o a)
  have cd : c ≠ d := by
    rintro rfl
    exact ho (hd.symm.trans (action_involutive m j hm true o c))
  have key := two_step_unique m j odd a b c d ab cd (congrArg Subtype.val hd.symm)
  rw [key.1]

private theorem root_neighbors_injective (m j : ℕ) (odd : m%2=1) :
    Function.Injective (physicalStep (2*m) j (by omega) true (root m (by omega))) := by
  intro a c eq
  obtain ⟨b,ab,cb⟩ := (by decide : ∀ a c : Fin 3, ∃ b, a ≠ b ∧ c ≠ b) a c
  exact (two_step_unique m j odd a b c b ab cb
    (congrArg (fun v => step (2*m) j true v b) (congrArg Subtype.val eq))).1

/-- An undirected group graph invariant under both left and right translations
cannot be one of the odd paired quaternion graphs. -/
theorem no_bitranslation_iso {B : Type*} [Group B] (K : SimpleGraph B)
    (left : ∀ t x y, K.Adj x y → K.Adj (t*x) (t*y))
    (right : ∀ t x y, K.Adj x y → K.Adj (x*t) (y*t))
    (m j : ℕ) (odd : m%2=1) :
    IsEmpty (graph m j (by omega) true ≃g K) := by
  refine ⟨fun f => ?_⟩
  let o := root m (by omega)
  let v (a : Fin 3) := physicalStep (2*m) j (by omega) true o a
  have inj : Function.Injective v := root_neighbors_injective m j odd
  have near (a : Fin 3) : K.Adj (f o) (f (v a)) := f.map_rel_iff.mpr (show
    (graph m j (by omega) true).Adj o (v a) from ⟨a,rfl⟩)
  let r := f o
  let x := f (v 0)
  have force (b : Fin 3) (hb : b ≠ 0) : x*r⁻¹*f (v b) = r := by
    by_contra hn
    let y := f (v b)
    let z := x*r⁻¹*y
    have xz : K.Adj x z := by
      simpa [z,r,mul_assoc] using left (x*r⁻¹) _ _ (near b)
    have yz : K.Adj y z := by
      simpa [z,r,x,mul_assoc] using right (r⁻¹*y) _ _ (near 0)
    have back (a : Fin 3) (ha : K.Adj (f (v a)) z) :
        (graph m j (by omega) true).Adj (v a) (f.symm z) :=
      f.map_rel_iff.mp (by simpa using ha)
    have neq : f.symm z ≠ o := fun h => hn (by simpa [z,y,r] using congrArg f h)
    have same := no_square_at_origin m j odd (v 0) (v b) (f.symm z)
      ⟨0,rfl⟩ (back 0 xz) ⟨b,rfl⟩ (back b yz) neq
    exact hb (inj same.symm)
  have impossible := inj (f.injective (mul_left_cancel ((force 1 (by decide)).trans
    (force 2 (by decide)).symm)))
  exact (by decide : (1 : Fin 3) ≠ 2) impossible

theorem no_conjugation_invariant_cayley_iso {B : Type*} [Group B] (S : Set B)
    (normal : ∀ t s, s ∈ S → t⁻¹*s*t ∈ S) (m j : ℕ) (odd : m%2=1) :
    IsEmpty (graph m j (by omega) true ≃g SimpleGraph.mulCayley S) := by
  apply no_bitranslation_iso _ _ _ m j odd
  · intro t x y h
    exact SimpleGraph.mulCayley_adj_mul_iff_right.mpr h
  · intro t x y h
    rw [SimpleGraph.mulCayley_adj] at h ⊢
    refine ⟨fun eq => h.1 (mul_right_cancel eq),?_⟩
    rcases h.2 with h | h
    · exact Or.inl (by simpa [mul_assoc] using normal t _ h)
    · exact Or.inr (by simpa [mul_assoc] using normal t _ h)

private theorem commutes_of_self_inverse {B : Type*} [Group B]
    (normal : ∀ H : Subgroup B, H.Normal) (s : B) (hs : s⁻¹ = s) (x : B) : x*s = s*x := by
  have sq : s*s=1 := by nth_rw 1 [← hs]; exact inv_mul_cancel _
  let H : Subgroup B := {
    carrier := {y | y=1 ∨ y=s}
    one_mem' := Or.inl rfl
    mul_mem' := by rintro a b (rfl|rfl) (rfl|rfl) <;> simp [sq]
    inv_mem' := by rintro a (rfl|rfl) <;> simp [hs] }
  have h := (normal H).conj_mem s (show s ∈ H from Or.inr rfl) x
  change x*s*x⁻¹=1 ∨ x*s*x⁻¹=s at h
  rcases h with h | h
  · have he : x*s=x := by simpa [mul_assoc] using congrArg (· * x) h
    have : s=1 := mul_left_cancel (he.trans (mul_one x).symm)
    simp [this]
  · simpa [mul_assoc] using congrArg (· * x) h

theorem no_dedekind_cayley_iso {B : Type*} [Group B]
    (normal : ∀ H : Subgroup B, H.Normal) (S : Set B) (m j : ℕ) (odd : m%2=1) :
    IsEmpty (graph m j (by omega) true ≃g SimpleGraph.mulCayley S) := by
  classical
  refine ⟨fun f => ?_⟩
  let o := root m (by omega)
  let K := SimpleGraph.mulCayley S
  let e : Physical (2*m) ≃ B := f.toEquiv.trans (Equiv.mulLeft (f o)⁻¹)
  have eo : e o = 1 := inv_mul_cancel _
  have adj (x y) : K.Adj (e x) (e y) ↔ (graph m j (by omega) true).Adj x y :=
    SimpleGraph.mulCayley_adj_mul_iff_right.trans f.map_rel_iff
  let v := physicalStep (2*m) j (by omega) true o
  let D := fun a : Fin 3 => e (v a)
  have inj : Function.Injective D := e.injective.comp (root_neighbors_injective m j odd)
  have near (a : Fin 3) : K.Adj 1 (D a) := eo ▸ (adj o (v a)).mpr ⟨a,rfl⟩
  have listInv (a : Fin 3) : ∃ b, D b = (D a)⁻¹ := by
    have h : K.Adj 1 (D a)⁻¹ := by
      simpa using (SimpleGraph.mulCayley_adj_mul_iff_right (d := (D a)⁻¹)).mpr (near a).symm
    obtain ⟨b,hb⟩ := (adj o (e.symm (D a)⁻¹)).mp (by simpa [eo] using h)
    exact ⟨b,by simpa [D,v] using congrArg e hb⟩
  choose perm hp using listInv
  have invol (a) : perm (perm a) = a := inj (by rw [hp,hp,inv_inv])
  obtain ⟨a,ha⟩ := (by decide : ∀ p : Fin 3 → Fin 3, (∀ i, p (p i)=i) → ∃ i, p i=i) perm invol
  have self : (D a)⁻¹=D a := (hp a).symm.trans (congrArg D ha)
  obtain ⟨b,hb⟩ := exists_ne a
  let z := D a * D b
  have nz : z ≠ 1 := by
    intro eq
    have eq' : D b = (D a)⁻¹ := by simpa [z] using congrArg (fun t => (D a)⁻¹*t) eq
    exact hb (inj (eq'.trans self))
  have az : K.Adj (D a) z := by
    simpa [z] using (SimpleGraph.mulCayley_adj_mul_iff_right (d := D a)).mpr (near b)
  have bz : K.Adj (D b) z := by
    simpa [z,commutes_of_self_inverse normal _ self (D b)] using
      (SimpleGraph.mulCayley_adj_mul_iff_right (d := D b)).mpr (near a)
  have back (i : Fin 3) (h : K.Adj (D i) z) :=
    (adj (v i) (e.symm z)).mp (by simpa [D] using h)
  have ne : e.symm z ≠ o := fun h => nz (by simpa [eo] using congrArg e h)
  have same := no_square_at_origin m j odd (v a) (v b) (e.symm z)
    ⟨a,rfl⟩ (back a az) ⟨b,rfl⟩ (back b bz) ne
  exact hb (inj (congrArg e same.symm))

theorem quaternion_vertex_transitive (m j : ℕ) (hm : 0 < m) (x y : Physical (2*m)) :
    ∃ f : graph m j hm true ≃g graph m j hm true, f x = y := by
  classical
  obtain ⟨F,xy,inj,sur,stepF⟩ := QuaternionTranslation.quaternion_colour_transitive m j hm x y
  let e := Equiv.ofBijective F ⟨fun _ _ h => inj _ _ h,sur⟩
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ },xy⟩
  intro a b
  change (∃ c, physicalStep (2*m) j _ true (F a) c = F b) ↔
    ∃ c, physicalStep (2*m) j _ true a c = b
  constructor
  · rintro ⟨c,h⟩
    exact ⟨c,inj _ _ ((stepF a c).trans h)⟩
  · rintro ⟨c,h⟩
    exact ⟨c,(stepF a c).symm.trans (congrArg F h)⟩

/-- Arbitrarily large catalogue instances simultaneously satisfying Fair and
lying outside both of the compared Cayley classes. -/
theorem unbounded_quaternion_examples (N j : ℕ) :
    let m := 6*N+3
    let V := Physical (2*m)
    let G := graph m j (by omega) true
    N < Fintype.card V ∧ 2 ≤ Fintype.card V ∧ G.Connected ∧
      (∀ x y : V, ∃ f : G ≃g G, f x=y) ∧ Fair G ∧
      (∀ (B : Type) [Group B], (∀ H : Subgroup B, H.Normal) →
        ∀ S : Set B, IsEmpty (G ≃g SimpleGraph.mulCayley S)) ∧
      (∀ (B : Type) [Group B] (S : Set B), (∀ t s, s ∈ S → t⁻¹*s*t ∈ S) →
        IsEmpty (G ≃g SimpleGraph.mulCayley S)) := by
  classical
  intro m V G
  have odd : m%2=1 := by dsimp [m]; omega
  have hF : Fair G := fair_all_odd_multiples_of_three m j odd (by dsimp [m]; omega)
  have card : Fintype.card V = 48*m := physical_card m
  refine ⟨by dsimp [m] at card; omega,by dsimp [m] at card; omega,?_,
    quaternion_vertex_transitive m j (by omega),hF,
    fun B _ h S => no_dedekind_cayley_iso h S m j odd,
    fun B _ S h => no_conjugation_invariant_cayley_iso S h m j odd⟩
  obtain ⟨r,_,hr,_,a,b,P,hP,_⟩ := hF
  let i : Fin r := ⟨0,hr⟩
  let _ : Nonempty (Physical (2*m)) := ⟨a i⟩
  constructor
  intro u v
  exact ⟨((P i).takeUntil u ((hP i).mem_support u)).reverse.append
    ((P i).takeUntil v ((hP i).mem_support v))⟩

#print axioms quaternion_vertex_transitive
#print axioms unbounded_quaternion_examples
#print axioms no_dedekind_cayley_iso
#print axioms no_bitranslation_iso
#print axioms no_conjugation_invariant_cayley_iso
#print axioms two_step_unique
#print axioms no_square_at_origin
end GillibertFairTraversal.PairedPhysicalCatalogue
