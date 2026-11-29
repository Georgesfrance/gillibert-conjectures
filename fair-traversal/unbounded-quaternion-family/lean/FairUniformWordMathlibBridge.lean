import FairPairedPathIncidence
import NaturalWeightedHamiltonianFamily
import Init.Data.List.Scan.Lemmas

namespace GillibertFairTraversal.UniformWordCatalogue
open SimpleGraph

variable {V : Type} [DecidableEq V]

def graph (f : V → Fin 3 → V)
    (hinv : ∀ x a, f (f x a) a = x) (hfree : ∀ x a, f x a ≠ x) : SimpleGraph V where
  Adj x y := ∃ a : Fin 3, f x a = y
  symm := ⟨by
    rintro x y ⟨a,ha⟩
    refine ⟨a,?_⟩
    rw [← ha]
    exact hinv x a⟩
  loopless := ⟨by rintro x ⟨a,ha⟩; exact hfree x a ha⟩

instance (f : V → Fin 3 → V) (hinv : ∀ x a, f (f x a) a = x)
    (hfree : ∀ x a, f x a ≠ x) : DecidableRel (graph f hinv hfree).Adj :=
  fun x y => inferInstanceAs (Decidable (∃ a : Fin 3, f x a = y))

def finish (f : V → Fin 3 → V) : List (Fin 3) → V → V
  | [], x => x
  | a::w, x => finish f w (f x a)

def run (f : V → Fin 3 → V) (hinv : ∀ x a, f (f x a) a = x)
    (hfree : ∀ x a, f x a ≠ x) :
    (w : List (Fin 3)) → (x : V) → (graph f hinv hfree).Walk x (finish f w x)
  | [], _ => .nil
  | a::w, x => .cons ⟨a,rfl⟩ (run f hinv hfree w (f x a))

theorem run_support (f : V → Fin 3 → V) (hinv : ∀ x a, f (f x a) a = x)
    (hfree : ∀ x a, f x a ≠ x) (w : List (Fin 3)) (x : V) :
    (run f hinv hfree w x).support = w.scanl f x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
      change x :: (run f hinv hfree w (f x a)).support = (a::w).scanl f x
      rw [ih,List.scanl_cons]

theorem run_isHamiltonian (f : V → Fin 3 → V) (hinv : ∀ x a, f (f x a) a = x)
    (hfree : ∀ x a, f x a ≠ x) (w : List (Fin 3)) (x : V)
    (hn : (w.scanl f x).Nodup) (hc : ∀ y, y ∈ w.scanl f x) :
    (run f hinv hfree w x).IsHamiltonian := by
  intro y
  rw [run_support]
  exact List.count_eq_one_of_mem hn (hc y)

/-- The vanilla Boolean predicate is genuine undirected walk-edge membership. -/
theorem containsEdge_support_iff {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (x y : V) :
    MatchingWord.containsEdge x y p.support = true ↔ s(x,y) ∈ p.edges := by
  induction p with
  | nil =>
      change MatchingWord.containsEdge x y [a] = true ↔ s(x,y) ∈ ([] : List (Sym2 V))
      simp [MatchingWord.containsEdge]
  | @cons a c b hac p ih =>
      change MatchingWord.containsEdge x y (a::p.support) = true ↔
        s(x,y) ∈ s(a,c)::p.edges
      have he : MatchingWord.containsEdge x y (a::p.support) =
          (decide ((x=a ∧ y=c) ∨ (x=c ∧ y=a)) ||
            MatchingWord.containsEdge x y p.support) := by
        cases p <;> rfl
      rw [he]
      simp only [Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons,Sym2.eq_iff]

theorem mem_of_count_once (starts : List V)
    (hon : ∀ x, @List.count V instBEqOfDecidableEq x starts = 1) (x : V) :
    x ∈ starts := by
  by_contra hx
  have hz : starts.count x = 0 := List.count_eq_zero.mpr hx
  have h := hon x
  omega

/-- A once-only list of starts gives the exact catalogue filter cardinality. -/
theorem countP_eq_univ_filter_card [Fintype V] (starts : List V)
    (hon : ∀ x, @List.count V instBEqOfDecidableEq x starts = 1) (p : V → Bool) :
    starts.countP p = (Finset.univ.filter fun x : V => p x).card := by
  have hn : starts.Nodup := List.nodup_iff_count_le_one.mpr (by
    intro x
    have h := hon x
    omega)
  have hf : (starts.filter p).toFinset = (Finset.univ.filter fun x : V => p x) := by
    ext x
    simp only [List.mem_toFinset,List.mem_filter,Finset.mem_filter,
      Finset.mem_univ,mem_of_count_once starts hon x,true_and,and_true]
  calc
    _ = (starts.filter p).length := List.countP_eq_length_filter
    _ = (starts.filter p).toFinset.card := (List.toFinset_card_of_nodup (hn.filter p)).symm
    _ = _ := congrArg Finset.card hf

theorem sum_list_indices {A : Type} (l : List A) (g : A → ℕ) :
    (∑ i : Fin l.length, g l[i]) = (l.map g).sum := by
  have he : List.ofFn (fun i : Fin l.length => l[i]) = l := List.ofFn_getElem
  have h := congrArg (fun r : List A => (r.map g).sum) he
  simpa only [List.map_ofFn,Function.comp_def,List.sum_ofFn] using h

/-- A parameter-independent interface matching the two physical UniformFamily definitions. -/
def UniformFamily (f : V → Fin 3 → V) (starts : List V) : Prop :=
  ∃ (family : List (ℕ × List (Fin 3))) (k : ℕ), 0 < k ∧ family ≠ [] ∧
    (∀ z ∈ family, 0 < z.1) ∧
    (∀ z ∈ family, ∀ s, (z.2.scanl f s).Nodup ∧ ∀ x, x ∈ z.2.scanl f s) ∧
    ∀ x a, (family.map (fun z => z.1 * starts.countP (fun s =>
      MatchingWord.containsEdge x (f x a) (z.2.scanl f s)))).sum = k

theorem fair_of_uniform_family [Fintype V] [Nonempty V]
    (f : V → Fin 3 → V) (hinv : ∀ x a, f (f x a) a = x)
    (hfree : ∀ x a, f x a ≠ x) (starts : List V)
    (hon : ∀ x, @List.count V instBEqOfDecidableEq x starts = 1)
    (hU : UniformFamily f starts) : Fair (graph f hinv hfree) := by
  obtain ⟨family,k,hk,hne,hpos,hham,hcov⟩ := hU
  have hlen : 0 < family.length := by cases family <;> simp_all
  let J := Fin family.length × V
  let A : J → V := fun j => j.2
  let B : J → V := fun j => finish f (family[j.1]).2 j.2
  let P : ∀ j : J, (graph f hinv hfree).Walk (A j) (B j) :=
    fun j => run f hinv hfree (family[j.1]).2 j.2
  let n : J → ℕ := fun j => (family[j.1]).1
  have hmem (i : Fin family.length) : family[i] ∈ family :=
    List.mem_iff_get.mpr ⟨i,rfl⟩
  have hP : ∀ j, (P j).IsHamiltonian := by
    intro j
    exact run_isHamiltonian f hinv hfree _ _
      (hham _ (hmem j.1) j.2).1 (hham _ (hmem j.1) j.2).2
  have hn : ∃ j, 0 < n j := by
    refine ⟨(⟨0,hlen⟩,Classical.choice ‹Nonempty V›),?_⟩
    exact hpos _ (hmem ⟨0,hlen⟩)
  apply fair_of_natural_weighted_hamiltonian_family (graph f hinv hfree)
    A B P hP n hn k hk
  intro e he
  induction e using Sym2.ind with
  | h x y =>
      change ∃ a : Fin 3, f x a = y at he
      obtain ⟨a,rfl⟩ := he
      have hcard (i : Fin family.length) :
          starts.countP (fun s => MatchingWord.containsEdge x (f x a)
            ((family[i]).2.scanl f s)) =
          (Finset.univ.filter fun s : V => s(x,f x a) ∈ (P (i,s)).edges).card := by
        rw [countP_eq_univ_filter_card starts hon]
        apply congrArg Finset.card
        ext s
        rw [Finset.mem_filter,Finset.mem_filter]
        simp only [Finset.mem_univ,true_and]
        have h := containsEdge_support_iff (P (i,s)) x (f x a)
        rw [run_support] at h
        exact h
      calc
        _ = ∑ i : Fin family.length, (family[i]).1 *
            (Finset.univ.filter fun s : V => s(x,f x a) ∈ (P (i,s)).edges).card := by
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.card_eq_sum_ones,Finset.sum_filter,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro s _
          split_ifs <;> simp only [n,mul_one,mul_zero]
        _ = ∑ i : Fin family.length, (family[i]).1 *
            starts.countP (fun s => MatchingWord.containsEdge x (f x a)
              ((family[i]).2.scanl f s)) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hcard i]
        _ = _ := sum_list_indices family (fun z => z.1 *
          starts.countP (fun s => MatchingWord.containsEdge x (f x a)
            (z.2.scanl f s)))
        _ = k := hcov x a

#print axioms containsEdge_support_iff
#print axioms countP_eq_univ_filter_card
#print axioms fair_of_uniform_family
end GillibertFairTraversal.UniformWordCatalogue
