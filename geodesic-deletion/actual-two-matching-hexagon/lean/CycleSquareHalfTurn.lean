import InvariantSquareHalfTurn
import OddGirthBypass

namespace GillibertGeodesicDeletion
open SimpleGraph

private theorem no_diagonal_of_two_steps
    {V : Type*} (G : SimpleGraph V) (hg : 4 ≤ G.girth)
    {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : x ≠ z) :
    ¬ G.Adj x z := by
  intro h
  have hp : (hyz.toWalk.cons hxy).IsPath := by
    rw [Walk.cons_isPath_iff]
    exact ⟨hyz.isPath_toWalk,by simp [hxy.ne,hxz]⟩
  have he := paths_eq_of_sum_length_lt_girth hp h.isPath_toWalk
    (by simp only [Walk.length_cons,Walk.length_nil]; omega)
  have hh := congrArg Walk.length he
  simp at hh

/-- A four-cycle in an invariant two-factor has a global half-turn,
with its coordinate chart, induced-square condition, and stabilization
all proved from the graph hypotheses. -/
theorem invariant_four_cycle_has_global_half_turn
    {V : Type*} [Fintype V] (G F : SimpleGraph V) [DecidableRel F.Adj]
    (hFG : F ≤ G) (hdeg : ∀ x, F.degree x = 2)
    (hVT : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (hinv : ∀ (φ : G ≃g G) x y, F.Adj (φ x) (φ y) ↔ F.Adj x y)
    (hg : 4 ≤ G.girth) {u : V} (c : F.Walk u u) (hc : c.IsCycle)
    (hlen : c.length = 4) :
    ∃ χ : G ≃g G, ∀ i : Fin 4,
      χ (c.getVert i.val) = c.getVert (squareHalfTurn i).val := by
  classical
  let e : Fin 4 → V := fun i => c.getVert i.val
  have he : Function.Injective e := by
    intro i j hij
    apply Fin.ext
    exact hc.getVert_injOn' (by change i.val ≤ c.length-1; omega)
      (by change j.val ≤ c.length-1; omega) hij
  have he4 : c.getVert 4 = u := by rw [← hlen]; simp
  have hf01 : F.Adj (e 0) (e 1) := c.adj_getVert_succ (by omega : 0 < c.length)
  have hf12 : F.Adj (e 1) (e 2) := c.adj_getVert_succ (by omega : 1 < c.length)
  have hf23 : F.Adj (e 2) (e 3) := c.adj_getVert_succ (by omega : 2 < c.length)
  have hf30 : F.Adj (e 3) (e 0) := by
    have hh := c.adj_getVert_succ (by omega : 3 < c.length)
    change F.Adj (c.getVert 3) (c.getVert 0)
    simpa only [he4,Walk.getVert_zero] using hh
  have h01 := hFG hf01
  have h12 := hFG hf12
  have h23 := hFG hf23
  have h30 := hFG hf30
  have h02 : ¬ G.Adj (e 0) (e 2) := no_diagonal_of_two_steps G hg h01 h12
    (he.ne (by decide : (0 : Fin 4) ≠ 2))
  have h13 : ¬ G.Adj (e 1) (e 3) := no_diagonal_of_two_steps G hg h12 h23
    (he.ne (by decide : (1 : Fin 4) ≠ 3))
  have h10 := h01.symm
  have h21 := h12.symm
  have h32 := h23.symm
  have h03 := h30.symm
  have h20 : ¬ G.Adj (e 2) (e 0) := fun h => h02 h.symm
  have h31 : ¬ G.Adj (e 3) (e 1) := fun h => h13 h.symm
  have hAdj : ∀ i j, G.Adj (e i) (e j) ↔ SquareAdj i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp_all [SquareAdj]
  have hrange : ∀ x, x ∈ c.support ↔ ∃ i : Fin 4, x = e i := by
    intro x
    constructor
    · intro hx
      obtain ⟨i,hi,hile⟩ := Walk.mem_support_iff_exists_getVert.mp hx
      by_cases hi4 : i < 4
      · exact ⟨⟨i,hi4⟩,hi.symm⟩
      · have hie : i = 4 := by omega
        refine ⟨0,?_⟩
        simpa [hie,he4,e] using hi.symm
    · rintro ⟨i,rfl⟩
      exact c.getVert_mem_support i.val
  have he0 : e 0 = u := by simp [e]
  let c' : F.Walk (e 0) (e 0) := c.copy he0.symm he0.symm
  have hc' : c'.IsCycle := by simpa [c'] using hc
  have hrange' : ∀ x, x ∈ c'.support ↔ ∃ i : Fin 4, x = e i := by simpa [c'] using hrange
  exact invariant_square_factor_has_global_half_turn G F hdeg hVT hinv e he hAdj c' hc' hrange'

#print axioms invariant_four_cycle_has_global_half_turn
end GillibertGeodesicDeletion
