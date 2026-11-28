import TwoMatchingHexagonFinitePatterns
import TwoMatchingHexagonWordRelations
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega

namespace GillibertGeodesicDeletion
open SimpleGraph

def actualHexagonMatchingSteps
    {H : Type*} [Group H] [DecidableEq H] {G : SimpleGraph H} {u : H}
    (c : G.Walk u u) (m : H) : Finset (Fin 6) :=
  Finset.univ.filter (fun i => c.getVert (i.val+1)=c.getVert i.val*m)

def actualOrientedHexagonLabel
    {H : Type*} [Group H] [DecidableEq H] {G : SimpleGraph H} {u : H}
    (c : G.Walk u u) (f m : H) (i : Fin 6) : Fin 3 :=
  if c.getVert (i.val+1)=c.getVert i.val*m then 0
  else if c.getVert (i.val+1)=c.getVert i.val*f then 1 else 2

private theorem actualHexagon_next_coordinate
    {H : Type*} {G : SimpleGraph H} {u : H} (c : G.Walk u u)
    (hlen : c.length=6) (i : Fin 6) :
    c.getVert (i+1).val=c.getVert (i.val+1) := by
  fin_cases i <;> first | rfl | (change c.getVert 0=c.getVert 6; rw [← hlen,Walk.getVert_zero,Walk.getVert_length])

theorem actualOrientedHexagonLabel_zero_iff
    {H : Type*} [Group H] [DecidableEq H] {G : SimpleGraph H} {u : H}
    (c : G.Walk u u) (f m : H) (i : Fin 6) :
    actualOrientedHexagonLabel c f m i=0 ↔
      c.getVert (i.val+1)=c.getVert i.val*m := by
  by_cases hm : c.getVert (i.val+1)=c.getVert i.val*m
  · simp [actualOrientedHexagonLabel,hm]
  · by_cases hf : c.getVert (i.val+1)=c.getVert i.val*f <;>
      simp [actualOrientedHexagonLabel,hm,hf]

theorem actualOrientedHexagonLabel_has_value
    {H : Type*} [Group H] [DecidableEq H] (G : SimpleGraph H)
    (f m : H) (hAdj : ∀ a b,G.Adj a b ↔ b=a*m ∨ b=a*f ∨ b=a*f⁻¹)
    {u : H} (c : G.Walk u u) (hlen : c.length=6) (i : Fin 6) :
    c.getVert (i.val+1)=c.getVert i.val*
      orientedHexLetterValue f m (actualOrientedHexagonLabel c f m i) := by
  have he := (hAdj _ _).mp (c.adj_getVert_succ (by omega : i.val < c.length))
  by_cases hm : c.getVert (i.val+1)=c.getVert i.val*m
  · rw [actualOrientedHexagonLabel, if_pos hm]
    exact hm
  · by_cases hf : c.getVert (i.val+1)=c.getVert i.val*f
    · rw [actualOrientedHexagonLabel, if_neg hm, if_pos hf]
      exact hf
    · have hi : c.getVert (i.val+1)=c.getVert i.val*f⁻¹ := (he.resolve_left hm).resolve_left hf
      simpa [actualOrientedHexagonLabel,hm,hf,orientedHexLetterValue] using hi

/-- All finite letter data is extracted from the ACTUAL simple hexagon.
The exact two matching steps are counted from its real group vertices.
No word, sign pattern, rotation, or no-backtracking premise is supplied. -/
theorem actual_two_matching_hexagon_supplies_letter_data
    {H : Type*} [Group H] [DecidableEq H] (G : SimpleGraph H)
    (f m : H) (hm : m*m=1)
    (hAdj : ∀ a b,G.Adj a b ↔ b=a*m ∨ b=a*f ∨ b=a*f⁻¹)
    {u : H} (c : G.Walk u u) (hc : c.IsCycle) (hlen : c.length=6)
    (hM : (actualHexagonMatchingSteps c m).card=2) :
    ∃ (v : Fin 6 → H) (L : Fin 6 → Fin 3),Function.Injective v ∧
      orientedHexagonNoBack L ∧ (Finset.univ.filter (fun i => L i=0)).card=2 ∧
      ∀ i : Fin 6,v (i+1)=v i*orientedHexLetterValue f m (L i) := by
  classical
  let v : Fin 6 → H := fun i => c.getVert i.val
  let L := actualOrientedHexagonLabel c f m
  have hv : Function.Injective v := by
    intro i j hij
    apply Fin.ext
    exact hc.getVert_injOn' (by change i.val ≤ c.length-1; omega)
      (by change j.val ≤ c.length-1; omega) hij
  have hedge (i : Fin 6) : v (i+1)=v i*orientedHexLetterValue f m (L i) := by
    change c.getVert (i+1).val=c.getVert i.val*_
    rw [actualHexagon_next_coordinate c hlen i]
    exact actualOrientedHexagonLabel_has_value G f m hAdj c hlen i
  have hNB : orientedHexagonNoBack L := by
    intro i hbad
    have hcancel : orientedHexLetterValue f m (L i)*
        orientedHexLetterValue f m (L (i+1))=1 := by
      rcases hbad with ⟨h0,h1⟩ | ⟨h0,h1⟩ | ⟨h0,h1⟩
      · simpa only [h0,h1,orientedHexLetterValue,ite_true] using hm
      · simp [h0,h1,orientedHexLetterValue]
      · simp [h0,h1,orientedHexLetterValue]
    have he : v ((i+1)+1)=v i := by
      rw [hedge (i+1),hedge i,mul_assoc,hcancel,mul_one]
    have hne : (i+1)+1≠i := by fin_cases i <;> decide
    exact hne (hv he)
  have hcount : (Finset.univ.filter (fun i => L i=0)).card=2 := by
    have hs : Finset.univ.filter (fun i => L i=0)=actualHexagonMatchingSteps c m := by
      ext i
      simp only [actualHexagonMatchingSteps,Finset.mem_filter,Finset.mem_univ,true_and]
      exact actualOrientedHexagonLabel_zero_iff c f m i
    rw [hs]
    exact hM
  exact ⟨v,L,hv,hNB,hcount,hedge⟩

#print axioms actualOrientedHexagonLabel_zero_iff
#print axioms actualOrientedHexagonLabel_has_value
#print axioms actual_two_matching_hexagon_supplies_letter_data
end GillibertGeodesicDeletion
