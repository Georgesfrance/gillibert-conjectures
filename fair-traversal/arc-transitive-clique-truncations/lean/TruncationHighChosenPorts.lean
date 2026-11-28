import HamiltonianInternalChordIndex
import TruncationTaggedPortBlocks

/-!
Verified actual entry/exit darts in HIGH, expressed using the true
Hamiltonian base enumeration and its internal chord index. The pivot
has a residual visit; the initial singleton uses its predecessor port.
-/

namespace GillibertFairTraversal.TruncationHighChosenPorts

open SimpleGraph HamiltonianPathPorts HamiltonianChordIndex WeightedTruncationPorts
open TruncationHighVisitOrder TruncationTaggedPorts
open InvariantThresholds IntrinsicTwoValueGain

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj]

def entryDart {a b : V} (p : H.Walk a b) (j : Fin (p.length+1))
    (hj : j.val < p.length)
    (hau : H.Adj (p.getVert 0) (p.getVert j.val))
    (i : Fin (p.length+1)) : H.Dart :=
  if hzero : i.val = 0 then outgoing H p ⟨i.val,by omega⟩
  else if hpivot : i = j then (chordDart H p j hau).symm
  else if hleft : i.val < j.val then outgoing H p ⟨i.val,by omega⟩
  else incoming H p i (by omega)

def exitDart {a b : V} (p : H.Walk a b) (j : Fin (p.length+1))
    (hau : H.Adj (p.getVert 0) (p.getVert j.val))
    (i : Fin (p.length+1)) (hi : i.val < p.length) : H.Dart :=
  if hzero : i.val = 0 then chordDart H p j hau
  else if hleft : i.val < j.val then incoming H p i (by omega)
  else outgoing H p ⟨i.val,hi⟩

omit [Fintype V] [DecidableEq V] [DecidableRel H.Adj] in
theorem entryDart_fst {a b : V} (p : H.Walk a b) (j : Fin (p.length+1))
    (hj : j.val < p.length)
    (hau : H.Adj (p.getVert 0) (p.getVert j.val)) (i : Fin (p.length+1)) :
    (entryDart H p j hj hau i).fst = p.getVert i.val := by
  unfold entryDart
  split_ifs with hz he hl
  · rfl
  · subst i
    rfl
  · rfl
  · exact incoming_fst H p i _

omit [Fintype V] [DecidableEq V] [DecidableRel H.Adj] in
theorem exitDart_fst {a b : V} (p : H.Walk a b) (j : Fin (p.length+1))
    (hau : H.Adj (p.getVert 0) (p.getVert j.val))
    (i : Fin (p.length+1)) (hi : i.val < p.length) :
    (exitDart H p j hau i hi).fst = p.getVert i.val := by
  unfold exitDart
  split_ifs with hz hl
  · change p.getVert 0 = p.getVert i.val
    rw [hz]
  · exact incoming_fst H p i _
  · rfl

def entryPort {a b : V} (p : H.Walk a b) (j : Fin (p.length+1))
    (hj : j.val < p.length)
    (hau : H.Adj (p.getVert 0) (p.getVert j.val))
    (i : Fin (p.length+1)) : Fibre H (p.getVert i.val) :=
  ⟨entryDart H p j hj hau i,entryDart_fst H p j hj hau i⟩

def exitPort {a b : V} (p : H.Walk a b) (j : Fin (p.length+1))
    (hau : H.Adj (p.getVert 0) (p.getVert j.val))
    (i : Fin (p.length+1)) (hi : i.val < p.length) : Fibre H (p.getVert i.val) :=
  ⟨exitDart H p j hau i hi,exitDart_fst H p j hau i hi⟩

omit [Fintype V] [DecidableRel H.Adj] in
theorem chosen_ports_ne {a b : V} (p : H.Walk a b) (hp : p.IsHamiltonian)
    (j : Fin (p.length+1)) (hj2 : 2 ≤ j.val) (hj : j.val < p.length)
    (hau : H.Adj (p.getVert 0) (p.getVert j.val))
    (i : Fin (p.length+1)) (hi : i.val < p.length) :
    entryPort H p j hj hau i ≠ exitPort H p j hau i hi := by
  intro he
  have hd := congrArg Subtype.val he
  change entryDart H p j hj hau i = exitDart H p j hau i hi at hd
  by_cases hz : i.val = 0
  · have hh := chord_ne_first_outgoing H p hp j hj2 hau (by omega)
    exact hh (by simpa [entryDart,exitDart,hz] using hd.symm)
  · by_cases heq : i = j
    · subst i
      have hh := chord_reverse_ne_pivot_outgoing H p hp j hj hau
      exact hh (by simpa [entryDart,exitDart,hz] using hd)
    · by_cases hl : i.val < j.val
      · have hh := interior_ports_ne H p hp i (by omega) hi
        exact hh (by simpa [entryDart,exitDart,hz,heq,hl] using hd.symm)
      · have hh := interior_ports_ne H p hp i (by omega) hi
        exact hh (by simpa [entryDart,exitDart,hz,heq,hl] using hd)

/-- Choose all actual full/residual blocks from the base HP, not from
a hypothetical connected factor. The final endpoint uses a free block. -/
theorem exists_chosen_high_blocks
    {d : ℕ} (hreg : ∀ v, H.degree v = d) (hd : 4 ≤ d)
    {a b : V} (p : H.Walk a b) (hp : p.IsHamiltonian)
    (j : Fin (p.length+1)) (hj2 : 2 ≤ j.val) (hj : j.val < p.length)
    (hau : H.Adj (p.getVert 0) (p.getVert j.val))
    (w : Sym2 H.Dart → ℝ) (D R : ℝ) (hR : 0 ≤ R)
    (hrows : ∀ v, ∀ x : Fibre H v, rowWeight (fibreWeight H w v) x = D)
    (htrans : ∀ v, WeightTransitive (fibreWeight H w v))
    (hexhi : ∀ v, ∃ x y : Fibre H v, x ≠ y ∧ fibreWeight H w v s(x,y) = R)
    (hexlo : ∀ v, ∃ x y : Fibre H v, x ≠ y ∧ fibreWeight H w v s(x,y) = 0) :
    let s := singletonDart H p j (by omega)
    let residual := D + (w s(s,(chordDart H p j hau).symm) +
      w s(s,outgoing H p ⟨j.val,hj⟩) - D) / ((d-3 : ℕ) : ℝ)
    ∃ C : ∀ i : Fin (p.length+1), TaggedBlock H s (some (p.getVert i.val)),
      (∀ i, (C i).first = entryDart H p j hj hau i) ∧
      (∀ i (hi : i.val < p.length), (C i).last = exitDart H p j hau i hi) ∧
      (∀ i, (if i = j then residual else D) ≤ graphWalkWeight w (C i).walk) := by
  classical
  dsimp only
  have hjzero : j.val ≠ 0 := by omega
  have hjzero' : j ≠ 0 := by
    intro he
    exact hjzero (congrArg Fin.val he)
  let s := singletonDart H p j (by omega)
  let residual := D + (w s(s,(chordDart H p j hau).symm) +
    w s(s,outgoing H p ⟨j.val,hj⟩) - D) / ((d-3 : ℕ) : ℝ)
  have hs : s.fst = p.getVert j.val := rfl
  have hchoose : ∀ i : Fin (p.length+1),
      ∃ B : TaggedBlock H s (some (p.getVert i.val)),
        B.first = entryDart H p j hj hau i ∧
        (∀ hi : i.val < p.length, B.last = exitDart H p j hau i hi) ∧
        (if i = j then residual else D) ≤ graphWalkWeight w B.walk := by
    intro i
    by_cases heq : i = j
    · subst i
      let r := entryPort H p j hj hau j
      let t := exitPort H p j hau j hj
      have hsr : (⟨s,hs⟩ : Fibre H (p.getVert j.val)) ≠ r := by
        intro he
        have hh := singleton_ne_chord_reverse H p hp j hj2 hau
        exact hh (by simpa [r,entryPort,entryDart,s,singletonDart_eq_incoming,hjzero,hjzero'] using congrArg Subtype.val he)
      have hst : (⟨s,hs⟩ : Fibre H (p.getVert j.val)) ≠ t := by
        intro he
        exact interior_ports_ne H p hp j (by omega) hj
          (by simpa [t,exitPort,exitDart,s,singletonDart_eq_incoming,hjzero,hjzero'] using congrArg Subtype.val he)
      have hrt := chosen_ports_ne H p hp j hj2 hj hau j hj
      obtain ⟨B,hfirst,hlast,hw⟩ := exists_residual_tagged_block H hreg hd s w D
        (hrows s.fst) r t hsr hst hrt
      refine ⟨B,hfirst,?_,?_⟩
      · intro _
        exact hlast
      · simpa [residual,r,t,entryPort,exitPort,entryDart,exitDart,hjzero,hjzero'] using hw
    · have hvs : p.getVert i.val ≠ s.fst := by
        intro hv
        rw [hs] at hv
        have hidx := hp.isPath.getVert_injOn
          (show i.val ≤ p.length by have := i.isLt; omega)
          (show j.val ≤ p.length by omega) hv
        exact heq (Fin.ext hidx)
      let r := entryPort H p j hj hau i
      by_cases hi : i.val < p.length
      · let t := exitPort H p j hau i hi
        obtain ⟨B,hfirst,hlast,hw⟩ := exists_full_tagged_block H hreg hd s w D
          (p.getVert i.val) hvs (hrows _) r t (chosen_ports_ne H p hp j hj2 hj hau i hi)
        refine ⟨B,hfirst,?_,?_⟩
        · intro _
          exact hlast
        · simpa only [if_neg heq] using hw
      · obtain ⟨B,hfirst,hw⟩ := exists_terminal_tagged_block H hreg hd s w D R hR
          (p.getVert i.val) hvs (hrows _) (htrans _) (hexhi _) (hexlo _) r
        refine ⟨B,hfirst,?_,?_⟩
        · intro hi'
          exact (hi hi').elim
        · simpa only [if_neg heq] using hw
  choose C hC using hchoose
  exact ⟨C,fun i => (hC i).1,fun i => (hC i).2.1,fun i => (hC i).2.2⟩

end GillibertFairTraversal.TruncationHighChosenPorts

#print axioms GillibertFairTraversal.TruncationHighChosenPorts.chosen_ports_ne
#print axioms GillibertFairTraversal.TruncationHighChosenPorts.exists_chosen_high_blocks
