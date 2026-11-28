import FairPairedBlockEdgePartition

/-! SOURCE ONLY, NOT CHECKED. Column counts for HIGH macros. LOW uses
the corresponding row fibers; both count the same proved index partition. -/
namespace GillibertFairTraversal

def pairColumnPredicate {A B : ℕ} (i : Fin B) : PairedEdgeIndex A B → Prop
  | .inl (_,j) => j=i
  | _ => False

def phaseColumnPredicate {A B : ℕ} (i : Fin (B-1)) : PairedEdgeIndex A B → Prop
  | .inr (.inl (_,j)) => j=i
  | _ => False

def allBridgesPredicate {A B : ℕ} : PairedEdgeIndex A B → Prop
  | .inr (.inr _) => True
  | _ => False

instance {A B : ℕ} (i : Fin B) : DecidablePred (pairColumnPredicate (A:=A) i) := by
  intro z
  cases z with
  | inl z => exact inferInstanceAs (Decidable (z.2=i))
  | inr z => exact isFalse id

instance {A B : ℕ} (i : Fin (B-1)) : DecidablePred (phaseColumnPredicate (A:=A) i) := by
  intro z
  rcases z with z | (z | z)
  · exact isFalse id
  · exact inferInstanceAs (Decidable (z.2=i))
  · exact isFalse id

instance {A B : ℕ} : DecidablePred (@allBridgesPredicate A B) := by
  intro z
  rcases z with z | (z | z)
  · exact isFalse id
  · exact isFalse id
  · exact isTrue True.intro

theorem pairColumn_card (A B : ℕ) (i : Fin B) :
    (Finset.univ.filter (pairColumnPredicate (A:=A) i)).card=A := by
  symm
  conv_lhs => rw [show A=(Finset.univ : Finset (Fin A)).card by simp]
  apply Finset.card_bij (fun q _ => (Sum.inl (q,i) : PairedEdgeIndex A B))
  · intro q _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  · intro q _ q' _ he
    exact congrArg Prod.fst (Sum.inl.inj he)
  · intro z hz
    rcases z with ⟨q,j⟩ | (z | z)
    · have hj : j=i := (Finset.mem_filter.mp hz).2
      subst j
      exact ⟨q,Finset.mem_univ _,rfl⟩
    · exact ((Finset.mem_filter.mp hz).2).elim
    · exact ((Finset.mem_filter.mp hz).2).elim

theorem phaseColumn_card (A B : ℕ) (i : Fin (B-1)) :
    (Finset.univ.filter (phaseColumnPredicate (A:=A) i)).card=A := by
  symm
  conv_lhs => rw [show A=(Finset.univ : Finset (Fin A)).card by simp]
  apply Finset.card_bij (fun q _ => (Sum.inr (Sum.inl (q,i)) : PairedEdgeIndex A B))
  · intro q _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  · intro q _ q' _ he
    exact congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj he))
  · intro z hz
    rcases z with z | (⟨q,j⟩ | z)
    · exact ((Finset.mem_filter.mp hz).2).elim
    · have hj : j=i := (Finset.mem_filter.mp hz).2
      subst j
      exact ⟨q,Finset.mem_univ _,rfl⟩
    · exact ((Finset.mem_filter.mp hz).2).elim

theorem allBridges_card (A B : ℕ) :
    (Finset.univ.filter (@allBridgesPredicate A B)).card=A-1 := by
  symm
  conv_lhs => rw [show A-1=(Finset.univ : Finset (Fin (A-1))).card by simp]
  apply Finset.card_bij (fun q _ => (Sum.inr (Sum.inr q) : PairedEdgeIndex A B))
  · intro q _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,True.intro⟩
  · intro q _ q' _ he
    exact Sum.inr.inj (Sum.inr.inj he)
  · intro z hz
    rcases z with z | (z | q)
    · exact ((Finset.mem_filter.mp hz).2).elim
    · exact ((Finset.mem_filter.mp hz).2).elim
    · exact ⟨q,Finset.mem_univ _,rfl⟩

#print axioms pairColumn_card
#print axioms phaseColumn_card
#print axioms allBridges_card
end GillibertFairTraversal
