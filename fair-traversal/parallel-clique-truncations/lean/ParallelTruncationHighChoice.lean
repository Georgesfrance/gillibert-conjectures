import ParallelTruncationTaggedPortBlocks
import ParallelHamiltonianPathPorts

/-! Lean-verified. HIGH uses two different copies of the first base edge.
All actual local paths are chosen from the verified port theorems. -/

namespace GillibertFairTraversal.ParallelTruncationHighChoice
open SimpleGraph ParallelWeightedPorts ParallelPathPorts
open ParallelTruncationHighLabelAssembly ParallelTruncationTaggedPorts
open InvariantThresholds IntrinsicTwoValueGain

variable {V : Type} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj] (m : ℕ)

def entryPort {a b : V} (p : H.Walk a b) (hlen : 0 < p.length)
    (c0 c1 : Fin m) (i : Fin (p.length+1)) : Fibre H m (p.getVert i.val) :=
  if hz : i.val = 0 then outgoingPort H m p i (by omega) c0
  else incomingPort H m p i (by omega) (if i.val = 1 then c1 else c0)

def exitPort {a b : V} (p : H.Walk a b) (c0 c1 : Fin m)
    (i : Fin (p.length+1)) (hi : i.val < p.length) : Fibre H m (p.getVert i.val) :=
  outgoingPort H m p i hi (if i.val = 0 then c1 else c0)

omit [Fintype V] [DecidableRel H.Adj] in
theorem chosen_ports_ne {a b : V} (p : H.Walk a b) (hp : p.IsHamiltonian)
    (hlen : 0 < p.length) (c0 c1 : Fin m) (hc : c0 ≠ c1)
    (i : Fin (p.length+1)) (hi : i.val < p.length) :
    entryPort H m p hlen c0 c1 i ≠ exitPort H m p c0 c1 i hi := by
  intro he
  by_cases hz : i.val = 0
  · have hh := congrArg (fun x : Fibre H m (p.getVert i.val) => x.val.2) he
    exact hc (by simpa [entryPort,exitPort,outgoingPort,outgoing,hz] using hh)
  · by_cases ho : i.val = 1
    · have hh := congrArg (fun x : Fibre H m (p.getVert i.val) => x.val.2) he
      exact hc (by simpa [entryPort,exitPort,incomingPort,incoming,outgoingPort,outgoing,hz,ho] using hh.symm)
    · have hh := interior_fibre_ports_ne H m p hp i (by omega) hi c0
      exact hh (by simpa only [entryPort,dif_neg hz,if_neg ho,exitPort,if_neg hz] using he)

omit [Fintype V] [DecidableEq V] [DecidableRel H.Adj] in
theorem chosen_ports_join {a b : V} (p : H.Walk a b) (hlen : 0 < p.length)
    (c0 c1 : Fin m) (i : Fin p.length) :
    parallelMate H m (exitPort H m p c0 c1 i.castSucc i.isLt).val =
      (entryPort H m p hlen c0 c1 i.succ).val := by
  have hz : i.succ.val ≠ 0 := Nat.succ_ne_zero i.val
  have heq : (if i.succ.val = 1 then c1 else c0) =
      (if i.castSucc.val = 0 then c1 else c0) := by
    change (if i.val+1 = 1 then c1 else c0) = (if i.val = 0 then c1 else c0)
    have htest : i.val+1 = 1 ↔ i.val = 0 := by omega
    simp only [htest]
  unfold exitPort entryPort
  rw [dif_neg hz,heq]
  change parallelMate H m (outgoing H m p i (if i.val = 0 then c1 else c0)) =
    incoming H m p i.succ _ (if i.val = 0 then c1 else c0)
  exact outgoing_mate_eq_incoming H m p i _

omit [Fintype V] [DecidableRel H.Adj] in
theorem pivot_ports_distinct {a b : V} (p : H.Walk a b) (hp : p.IsHamiltonian)
    (hlen : 2 ≤ p.length) (c0 c1 : Fin m) (hc : c0 ≠ c1) :
    let i1 : Fin (p.length+1) := ⟨1,by omega⟩
    let s := incomingPort H m p i1 (by change (0 : ℕ) < 1; omega) c0
    let u := entryPort H m p (by omega) c0 c1 i1
    let t := exitPort H m p c0 c1 i1 (by change 1 < p.length; omega)
    u ≠ s ∧ t ≠ s ∧ u ≠ t := by
  dsimp only
  refine ⟨?_,?_,chosen_ports_ne H m p hp (by omega) c0 c1 hc _ (by change 1 < p.length; omega)⟩
  · intro he
    have hh := congrArg (fun x : Fibre H m (p.getVert 1) => x.val.2) he
    exact hc (by simpa [entryPort,incomingPort,incoming] using hh.symm)
  · intro he
    exact interior_fibre_ports_ne H m p hp ⟨1,by omega⟩ (by change (0 : ℕ) < 1; omega)
      (by change 1 < p.length; omega) c0 (by simpa [exitPort] using he.symm)

theorem exists_chosen_parallel_high_blocks
    {r : ℕ} (hreg : ∀ v, H.degree v = r) (hd : 4 ≤ r*m)
    {a b : V} (p : H.Walk a b) (hp : p.IsHamiltonian) (hlen : 2 ≤ p.length)
    (c0 c1 : Fin m) (hc : c0 ≠ c1)
    (w : Sym2 (ParallelPort H m) → ℝ) (D R : ℝ) (hR : 0 ≤ R)
    (hrows : ∀ v, ∀ x : Fibre H m v, rowWeight (fibreWeight H m w v) x = D)
    (htrans : ∀ v, WeightTransitive (fibreWeight H m w v))
    (hexhi : ∀ v, ∃ x y : Fibre H m v, x ≠ y ∧ fibreWeight H m w v s(x,y) = R)
    (hexlo : ∀ v, ∃ x y : Fibre H m v, x ≠ y ∧ fibreWeight H m w v s(x,y) = 0) :
    let i1 : Fin (p.length+1) := ⟨1,by omega⟩
    let s := (incomingPort H m p i1 (by change (0 : ℕ) < 1; omega) c0).val
    let residual := D + (w s(s,(entryPort H m p (by omega) c0 c1 i1).val) +
      w s(s,(exitPort H m p c0 c1 i1 (by change 1 < p.length; omega)).val) - D)/((r*m-3 : ℕ) : ℝ)
    ∃ C : ∀ i : Fin (p.length+1), TaggedBlock H m s (some (p.getVert i.val)),
      (∀ i, (C i).first = (entryPort H m p (by omega) c0 c1 i).val) ∧
      (∀ i (hi : i.val < p.length), (C i).last = (exitPort H m p c0 c1 i hi).val) ∧
      (∀ i, (if i = i1 then residual else D) ≤ graphWalkWeight w (C i).walk) := by
  classical
  dsimp only
  let i1 : Fin (p.length+1) := ⟨1,by omega⟩
  let s := (incomingPort H m p i1 (by change (0 : ℕ) < 1; omega) c0).val
  let residual := D + (w s(s,(entryPort H m p (by omega) c0 c1 i1).val) +
    w s(s,(exitPort H m p c0 c1 i1 (by change 1 < p.length; omega)).val) - D)/((r*m-3 : ℕ) : ℝ)
  have hs : s.1.fst = p.getVert i1.val := rfl
  have hchoose : ∀ i : Fin (p.length+1),
      ∃ B : TaggedBlock H m s (some (p.getVert i.val)),
        B.first = (entryPort H m p (by omega) c0 c1 i).val ∧
        (∀ hi : i.val < p.length, B.last = (exitPort H m p c0 c1 i hi).val) ∧
        (if i = i1 then residual else D) ≤ graphWalkWeight w B.walk := by
    intro i
    by_cases heq : i = i1
    · subst i
      let u := entryPort H m p (by omega) c0 c1 i1
      let t := exitPort H m p c0 c1 i1 (by change 1 < p.length; omega)
      have hsu : (⟨s,hs⟩ : Fibre H m (p.getVert i1.val)) ≠ u := by
        intro he
        have hh := congrArg (fun x : Fibre H m (p.getVert i1.val) => x.val.2) he
        exact hc (by simpa [s,u,entryPort,incomingPort,incoming,i1] using hh)
      have hst : (⟨s,hs⟩ : Fibre H m (p.getVert i1.val)) ≠ t := by
        intro he
        exact interior_fibre_ports_ne H m p hp i1 (by change (0 : ℕ) < 1; omega) (by change 1 < p.length; omega) c0
          (by simpa [s,t,exitPort,i1] using he)
      have hut := chosen_ports_ne H m p hp (by omega) c0 c1 hc i1 (by change 1 < p.length; omega)
      obtain ⟨B,hfirst,hlast,hw⟩ := exists_residual_tagged_block H m hreg hd s w D
        (hrows s.1.fst) u t hsu hst hut
      refine ⟨B,hfirst,fun _ => hlast,?_⟩
      simpa [residual,u,t] using hw
    · have hvs : p.getVert i.val ≠ s.1.fst := by
        intro hv
        rw [hs] at hv
        have hh := hp.isPath.getVert_injOn
          (show i.val ≤ p.length by have := i.isLt; omega)
          (show i1.val ≤ p.length by dsimp [i1]; omega) hv
        exact heq (Fin.ext hh)
      let u := entryPort H m p (by omega) c0 c1 i
      by_cases hi : i.val < p.length
      · let t := exitPort H m p c0 c1 i hi
        obtain ⟨B,hfirst,hlast,hw⟩ := exists_full_tagged_block H m hreg hd s w D
          (p.getVert i.val) hvs (hrows _) u t (chosen_ports_ne H m p hp (by omega) c0 c1 hc i hi)
        exact ⟨B,hfirst,fun _ => hlast,by simpa only [if_neg heq] using hw⟩
      · obtain ⟨B,hfirst,hw⟩ := exists_terminal_tagged_block H m hreg hd s w D R hR
          (p.getVert i.val) hvs (hrows _) (htrans _) (hexhi _) (hexlo _) u
        exact ⟨B,hfirst,fun hi' => (hi hi').elim,by simpa only [if_neg heq] using hw⟩
  choose C hC using hchoose
  exact ⟨C,fun i => (hC i).1,fun i => (hC i).2.1,fun i => (hC i).2.2⟩

end GillibertFairTraversal.ParallelTruncationHighChoice

#print axioms GillibertFairTraversal.ParallelTruncationHighChoice.chosen_ports_join
#print axioms GillibertFairTraversal.ParallelTruncationHighChoice.exists_chosen_parallel_high_blocks
