import FairPairedBlockEdgePartition

/-! SOURCE ONLY. Exact cardinalities of the three actual index families. -/
namespace GillibertFairTraversal

def pairFiberPredicate {A B : ℕ} (i : Fin A) : PairedEdgeIndex A B → Prop
  | .inl (i',_) => i'=i
  | _ => False

def phaseFiberPredicate {A B : ℕ} (i : Fin A) : PairedEdgeIndex A B → Prop
  | .inr (.inl (i',_)) => i'=i
  | _ => False

def bridgeFiberPredicate {A B : ℕ} (i : Fin (A-1)) : PairedEdgeIndex A B → Prop
  | .inr (.inr i') => i'=i
  | _ => False

instance {A B : ℕ} (i : Fin A) : DecidablePred (pairFiberPredicate (B:=B) i) := by
  intro z; cases z with
  | inl z => exact inferInstanceAs (Decidable (z.1=i))
  | inr z => exact isFalse id

instance {A B : ℕ} (i : Fin A) : DecidablePred (phaseFiberPredicate (B:=B) i) := by
  intro z; rcases z with z | (z | z)
  · exact isFalse id
  · exact inferInstanceAs (Decidable (z.1=i))
  · exact isFalse id

instance {A B : ℕ} (i : Fin (A-1)) : DecidablePred (bridgeFiberPredicate (B:=B) i) := by
  intro z; rcases z with z | (z | z)
  · exact isFalse id
  · exact isFalse id
  · exact inferInstanceAs (Decidable (z=i))

theorem pairFiber_card (A B : ℕ) (i : Fin A) :
    (Finset.univ.filter (pairFiberPredicate (B:=B) i)).card=B := by
  symm
  conv_lhs => rw [show B=(Finset.univ : Finset (Fin B)).card by simp]
  apply Finset.card_bij (fun j _ => (Sum.inl (i,j) : PairedEdgeIndex A B))
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  · intro j hj k hk he
    exact congrArg Prod.snd (Sum.inl.inj he)
  · intro z hz
    rcases z with ⟨i',j⟩ | (z | z)
    · have hi : i'=i := (Finset.mem_filter.mp hz).2
      subst i'
      exact ⟨j,Finset.mem_univ _,rfl⟩
    · exact ((Finset.mem_filter.mp hz).2).elim
    · exact ((Finset.mem_filter.mp hz).2).elim

theorem phaseFiber_card (A B : ℕ) (i : Fin A) :
    (Finset.univ.filter (phaseFiberPredicate (B:=B) i)).card=B-1 := by
  symm
  conv_lhs => rw [show B-1=(Finset.univ : Finset (Fin (B-1))).card by simp]
  apply Finset.card_bij (fun j _ => (Sum.inr (Sum.inl (i,j)) : PairedEdgeIndex A B))
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  · intro j hj k hk he
    exact congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj he))
  · intro z hz
    rcases z with z | (⟨i',j⟩ | z)
    · exact ((Finset.mem_filter.mp hz).2).elim
    · have hi : i'=i := (Finset.mem_filter.mp hz).2
      subst i'
      exact ⟨j,Finset.mem_univ _,rfl⟩
    · exact ((Finset.mem_filter.mp hz).2).elim

theorem bridgeFiber_card (A B : ℕ) (i : Fin (A-1)) :
    (Finset.univ.filter (bridgeFiberPredicate (B:=B) i)).card=1 := by
  have hs : Finset.univ.filter (bridgeFiberPredicate (B:=B) i)=
      {(Sum.inr (Sum.inr i) : PairedEdgeIndex A B)} := by
    ext z
    rcases z with z | (z | z) <;>
      simp [bridgeFiberPredicate]
  rw [hs]
  exact Finset.card_singleton _

#print axioms pairFiber_card
#print axioms phaseFiber_card
#print axioms bridgeFiber_card
end GillibertFairTraversal
