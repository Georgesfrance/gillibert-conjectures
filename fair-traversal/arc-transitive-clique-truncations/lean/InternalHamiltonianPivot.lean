import WeightedHamiltonianBlockAssembly
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Tactic.ByContra

/-! SOURCE ONLY until checked. Derive the actual internal chord/split
used in HIGH from degree>=4 and an actual Hamiltonian base path. -/

namespace GillibertFairTraversal
open SimpleGraph

private theorem length_ge_two_of_end_ne_snd {V : Type*} {G : SimpleGraph V}
    {a u : V} (q : G.Walk a u) (hne : u ≠ a) (hs : u ≠ q.snd) :
    2 ≤ q.length := by
  cases q with
  | nil => exact (hne rfl).elim
  | cons hab q =>
    cases q with
    | nil => exact (hs rfl).elim
    | cons hbc q => simp only [Walk.length_cons]; omega

/-- The base Hamiltonian path has a chord to a genuinely internal pivot,
with a true split and the three distinct neighbour ports needed by HIGH. -/
theorem exists_internal_hamiltonian_pivot
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {a b : V} (p : G.Walk a b)
    (hp : p.IsHamiltonian) (hdeg : 4 ≤ G.degree a) :
    ∃ u : V, ∃ q : G.Walk a u, ∃ r : G.Walk u b,
      G.Adj a u ∧ q.append r = p ∧ 2 ≤ q.length ∧ ¬ r.Nil ∧
      q.penultimate ≠ a ∧ r.snd ≠ a ∧ q.penultimate ≠ r.snd := by
  classical
  have hex : ∃ u ∈ G.neighborFinset a, u ≠ p.snd ∧ u ≠ b := by
    by_contra! hbad
    have hsub : G.neighborFinset a ⊆ {p.snd,b} := by
      intro u hu
      by_cases hs : u = p.snd
      · simp [hs]
      · have hb : u = b := hbad u hu hs
        simp [hb]
    have hc := Finset.card_le_card hsub
    have htwo : ({p.snd,b} : Finset V).card ≤ 2 := by
      have h := Finset.card_insert_le p.snd ({b} : Finset V)
      simpa using h
    rw [G.card_neighborFinset_eq_degree] at hc
    omega
  obtain ⟨u,hu,hus,hub⟩ := hex
  have hau : G.Adj a u := (G.mem_neighborFinset a u).mp hu
  have hua : u ≠ a := (G.ne_of_adj hau).symm
  have hum : u ∈ p.support := hp.mem_support u
  let q := p.takeUntil u hum
  let r := p.dropUntil u hum
  have hqr : q.append r = p := p.take_spec hum
  have hqp : q.IsPath := by
    have hh := hp.isPath
    rw [← hqr] at hh
    exact hh.of_append_left
  have hqn : ¬ q.Nil := by
    intro h
    exact hua (Walk.Nil.eq h).symm
  have hqs : q.snd = p.snd := p.snd_takeUntil hua hum
  have hql : 2 ≤ q.length := length_ge_two_of_end_ne_snd q hua (by simpa [hqs] using hus)
  have hrn : ¬ r.Nil := by
    intro h
    exact hub (Walk.Nil.eq h)
  have hpa : q.penultimate ≠ a := by
    intro he
    have hn : q.dropLast.Nil := hqp.dropLast.nil_iff_eq.mpr he.symm
    have hz : q.dropLast.length = 0 := Walk.length_eq_zero_iff.mpr hn
    have hl := q.length_dropLast
    omega
  have hnod := hp.isPath.support_nodup
  rw [← hqr, Walk.support_append] at hnod
  have hd := (List.nodup_append.mp hnod).2.2
  have hqm : q.penultimate ∈ q.support :=
    List.mem_of_mem_dropLast (q.penultimate_mem_dropLast_support hqn)
  have hrm : r.snd ∈ r.support.tail := r.snd_mem_tail_support hrn
  have hsa : r.snd ≠ a := (hd a q.start_mem_support r.snd hrm).symm
  have hps : q.penultimate ≠ r.snd := hd q.penultimate hqm r.snd hrm
  exact ⟨u,q,r,hau,hqr,hql,hrn,hpa,hsa,hps⟩

#print axioms exists_internal_hamiltonian_pivot
end GillibertFairTraversal
