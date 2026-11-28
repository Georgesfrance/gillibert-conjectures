import WeightedHandshake
import CliqueTruncationWeightedPorts

/-! SOURCE ONLY until checked. Derive total actual edge weight from the
common internal fibre row and actual external matching weight. -/

namespace GillibertFairTraversal
open SimpleGraph WeightedTruncationPorts TwoValueFreeGain IntrinsicTwoValueGain
open CompleteWeightReindexing DeletedPortResidualMean

theorem truncation_neighbor_weight_eq
    {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (w : Sym2 H.Dart → ℝ) (D beta : ℝ)
    (hrows : ∀ v, ∀ a : Fibre H v, rowWeight (fibreWeight H w v) a = D)
    (hexternal : ∀ a : H.Dart, w s(a,a.symm) = beta) (a : H.Dart) :
    (∑ b : (cliqueTruncation H).neighborSet a, w s(a,b.val)) = D + beta := by
  classical
  let F : Finset H.Dart := Finset.univ.filter fun b => b.fst = a.fst
  have ha : a ∈ F := by simp [F]
  have hnot : a.symm ∉ F.erase a := by
    intro h
    have he := (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2
    exact a.snd_ne_fst he
  have hset : (cliqueTruncation H).neighborFinset a = insert a.symm (F.erase a) := by
    ext b
    rw [SimpleGraph.mem_neighborFinset]
    change ((a.fst = b.fst ∧ a ≠ b) ∨ b = a.symm) ↔ _
    simp only [Finset.mem_insert,Finset.mem_erase,F,Finset.mem_filter,Finset.mem_univ,true_and]
    aesop
  have hfull : (∑ b ∈ F, w s(a,b)) = ∑ b : Fibre H a.fst, w s(a,b.val) :=
    Finset.sum_subtype F (fun b => by simp only [F,Finset.mem_filter,Finset.mem_univ,true_and]) _
  have hlocal := rowWeight_add_diag (fibreWeight H w a.fst) (⟨a,rfl⟩ : Fibre H a.fst)
  rw [hrows] at hlocal
  simp only [fibreWeight,pullbackWeight,Sym2.map_mk] at hlocal
  rw [← hfull] at hlocal
  have herase := Finset.sum_erase_add F (fun b => w s(a,b)) ha
  have hrest : (∑ b ∈ F.erase a, w s(a,b)) = D := by linarith
  have hn : (∑ b ∈ (cliqueTruncation H).neighborFinset a, w s(a,b)) =
      ∑ b : (cliqueTruncation H).neighborSet a, w s(a,b.val) :=
    Finset.sum_subtype _ (fun b => by rw [SimpleGraph.mem_neighborFinset]; rfl) _
  rw [← hn,hset,Finset.sum_insert hnot,hexternal,hrest]
  ring

theorem truncation_total_weight_eq
    {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (d : ℕ) (hreg : ∀ v, H.degree v = d) (w : Sym2 H.Dart → ℝ) (D beta : ℝ)
    (hrows : ∀ v, ∀ a : Fibre H v, rowWeight (fibreWeight H w v) a = D)
    (hexternal : ∀ a : H.Dart, w s(a,a.symm) = beta) :
    2 * (∑ e : (cliqueTruncation H).edgeSet, w e.val) =
      (Fintype.card V : ℝ) * (d : ℝ) * (D + beta) := by
  have hh := weighted_handshake (cliqueTruncation H) w
  simp_rw [truncation_neighbor_weight_eq H w D beta hrows hexternal] at hh
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    cliqueTruncation_card_vertices H d hreg,Nat.cast_mul] at hh
  calc
    _ = (d : ℝ) * (Fintype.card V : ℝ) * (D + beta) := hh.symm
    _ = _ := by ring

#print axioms truncation_neighbor_weight_eq
#print axioms truncation_total_weight_eq
end GillibertFairTraversal
