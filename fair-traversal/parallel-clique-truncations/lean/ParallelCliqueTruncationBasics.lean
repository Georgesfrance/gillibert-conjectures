import CliqueTruncationWeightedPorts
import CliqueTruncationAutomorphisms

/-! Locally verified actual parallel-port clique replacement of a simple
base. Copy labels are vertices, not implicit multigraph edges. -/

namespace GillibertFairTraversal

open SimpleGraph

abbrev ParallelPort {V : Type} (H : SimpleGraph V) (m : ℕ) := H.Dart × Fin m

def parallelMate {V : Type} (H : SimpleGraph V) (m : ℕ)
    (a : ParallelPort H m) : ParallelPort H m := (a.1.symm,a.2)

@[simp] theorem parallelMate_mate {V : Type} (H : SimpleGraph V) (m : ℕ)
    (a : ParallelPort H m) : parallelMate H m (parallelMate H m a) = a := by
  cases a
  simp only [parallelMate,Dart.symm_symm]

theorem parallelMate_fst_ne {V : Type} (H : SimpleGraph V) (m : ℕ)
    (a : ParallelPort H m) : (parallelMate H m a).1.fst ≠ a.1.fst := a.1.snd_ne_fst

def parallelCliqueTruncation {V : Type} (H : SimpleGraph V) (m : ℕ) :
    SimpleGraph (ParallelPort H m) where
  Adj a b := (a.1.fst = b.1.fst ∧ a ≠ b) ∨ b = parallelMate H m a
  symm := ⟨by
    intro a b hab
    rcases hab with hab | hab
    · exact Or.inl ⟨hab.1.symm,hab.2.symm⟩
    · right
      rw [hab,parallelMate_mate]⟩
  loopless := ⟨by
    intro a hab
    rcases hab with hab | hab
    · exact hab.2 rfl
    · exact (parallelMate_fst_ne H m a) (congrArg (fun b => b.1.fst) hab).symm⟩

instance parallelCliqueTruncationAdjDecidable {V : Type} [DecidableEq V]
    (H : SimpleGraph V) (m : ℕ) : DecidableRel (parallelCliqueTruncation H m).Adj :=
  fun a b => inferInstanceAs (Decidable ((a.1.fst = b.1.fst ∧ a ≠ b) ∨ b = parallelMate H m a))

abbrev ParallelFibre {V : Type} (H : SimpleGraph V) (m : ℕ) (v : V) :=
  {a : ParallelPort H m // a.1.fst = v}

def parallelFibrePairEquiv {V : Type} (H : SimpleGraph V) (m : ℕ) (v : V) :
    ParallelFibre H m v ≃ WeightedTruncationPorts.Fibre H v × Fin m where
  toFun a := (⟨a.val.1,a.property⟩,a.val.2)
  invFun a := ⟨(a.1.val,a.2),a.1.property⟩
  left_inv a := by cases a; rfl
  right_inv a := by rcases a with ⟨⟨a,ha⟩,i⟩; rfl

theorem parallelFibre_card {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (m r : ℕ)
    (hreg : ∀ v, H.degree v = r) (v : V) :
    Fintype.card (ParallelFibre H m v) = r*m := by
  rw [Fintype.card_congr (parallelFibrePairEquiv H m v),Fintype.card_prod,
    WeightedTruncationPorts.card_fibre H hreg,Fintype.card_fin]

theorem parallelPort_card {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (m r : ℕ)
    (hreg : ∀ v, H.degree v = r) :
    Fintype.card (ParallelPort H m) = (r*m)*Fintype.card V := by
  rw [Fintype.card_prod,Fintype.card_fin,cliqueTruncation_card_vertices H r hreg]
  ring

theorem parallelCliqueTruncation_degree {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (m r : ℕ)
    (hreg : ∀ v, H.degree v = r) (a : ParallelPort H m) :
    (parallelCliqueTruncation H m).degree a = r*m := by
  classical
  let F : Finset (ParallelPort H m) := Finset.univ.filter fun b => b.1.fst = a.1.fst
  have hF : F.card = r*m := by
    calc
      _ = Fintype.card (ParallelFibre H m a.1.fst) := by simp [F,Fintype.card_subtype]
      _ = _ := parallelFibre_card H m r hreg a.1.fst
  have ha : a ∈ F := by simp [F]
  have hmate : parallelMate H m a ∉ F := by simp [F,parallelMate_fst_ne H m a]
  have hset : (parallelCliqueTruncation H m).neighborFinset a = insert (parallelMate H m a) (F.erase a) := by
    ext b
    rw [SimpleGraph.mem_neighborFinset]
    change ((a.1.fst = b.1.fst ∧ a ≠ b) ∨ b = parallelMate H m a) ↔ _
    simp only [Finset.mem_insert,Finset.mem_erase,F,Finset.mem_filter,Finset.mem_univ,true_and]
    aesop
  rw [← SimpleGraph.card_neighborFinset_eq_degree,hset]
  rw [Finset.card_insert_of_notMem (fun h => hmate (Finset.mem_of_mem_erase h)),
    Finset.card_erase_of_mem ha,hF]
  have hpos : 0 < r*m := by rw [← hF]; exact Finset.card_pos.mpr ⟨a,ha⟩
  omega

end GillibertFairTraversal

#print axioms GillibertFairTraversal.parallelFibre_card
#print axioms GillibertFairTraversal.parallelPort_card
#print axioms GillibertFairTraversal.parallelCliqueTruncation_degree
