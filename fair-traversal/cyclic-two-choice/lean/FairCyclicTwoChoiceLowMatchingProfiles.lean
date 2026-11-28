import FairCyclicTwoChoiceLowRimProfiles

/-! SOURCE ONLY. The actual LOW omits exactly the initial matching class. -/
namespace GillibertFairTraversal.CyclicTwoChoice
open CyclicVoltage

theorem low_matching_class_filter (c mu : ℕ) [NeZero c] [NeZero mu]
    (hc : 3 ≤ c) (hmu : 2 ≤ mu) (alpha beta : ZMod c → ZMod mu)
    (choice : ZMod c → Bool) (branch : ZMod c) (hunits : ∀i,IsUnit (beta i-alpha i))
    (i : Fin (c-1)) :
    (Finset.univ.filter fun z : PairedEdgeIndex c mu =>
      consecutiveEdge (lowVertexOrder c mu alpha beta choice branch hunits)
        (pairedEdgeMap c mu (NeZero.pos c) (NeZero.pos mu) z)∈
      (edgeClass c mu alpha beta (blockAt branch (i.val+1),0)).image Subtype.val)=
    Finset.univ.filter (bridgeFiberPredicate (B:=mu) i) := by
  ext z
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  rcases z with ⟨i',q⟩ | (⟨i',q⟩ | k)
  · rw [low_pair_class c mu hc hmu alpha beta choice branch hunits]
    change (_,_) = (_,_) ↔ False
    constructor
    · intro he
      have hh := congrArg (fun z : ClassIndex c => z.2.val) he
      cases hchoice : choice (blockAt branch i'.val) <;> simp [hchoice] at hh
    · exact False.elim
  · rw [low_phase_class c mu hc hmu alpha beta choice branch hunits]
    change (_,_) = (_,_) ↔ False
    constructor
    · intro he
      have hh := congrArg (fun z : ClassIndex c => z.2.val) he
      cases hchoice : choice (blockAt branch i'.val) <;> simp [hchoice] at hh
    · exact False.elim
  · rw [low_bridge_class c mu hc hmu alpha beta choice branch hunits]
    change (_,_) = (_,_) ↔ k=i
    constructor
    · intro he
      have hi : (⟨i.val+1,by have := i.isLt; omega⟩ : Fin c)=
          (⟨k.val+1,by have := k.isLt; omega⟩ : Fin c) :=
        lowBlockAt_injective c branch (congrArg Prod.fst he)
      apply Fin.ext
      have hh := congrArg (fun z : Fin c => z.val) hi
      change i.val+1=k.val+1 at hh
      change k.val=i.val
      omega
    · rintro rfl
      rfl

theorem low_initial_matching_class_filter (c mu : ℕ) [NeZero c] [NeZero mu]
    (hc : 3 ≤ c) (hmu : 2 ≤ mu) (alpha beta : ZMod c → ZMod mu)
    (choice : ZMod c → Bool) (branch : ZMod c) (hunits : ∀i,IsUnit (beta i-alpha i)) :
    (Finset.univ.filter fun z : PairedEdgeIndex c mu =>
      consecutiveEdge (lowVertexOrder c mu alpha beta choice branch hunits)
        (pairedEdgeMap c mu (NeZero.pos c) (NeZero.pos mu) z)∈
      (edgeClass c mu alpha beta (branch+1,0)).image Subtype.val)=∅ := by
  ext z
  apply iff_of_false ?_ (by simp)
  intro hz
  have he := (Finset.mem_filter.mp hz).2
  rcases z with ⟨i,q⟩ | (⟨i,q⟩ | k)
  · rw [low_pair_class c mu hc hmu alpha beta choice branch hunits] at he
    have hh := congrArg (fun z : ClassIndex c => z.2.val) he
    cases hchoice : choice (blockAt branch i.val) <;> simp [hchoice] at hh
  · rw [low_phase_class c mu hc hmu alpha beta choice branch hunits] at he
    have hh := congrArg (fun z : ClassIndex c => z.2.val) he
    cases hchoice : choice (blockAt branch i.val) <;> simp [hchoice] at hh
  · rw [low_bridge_class c mu hc hmu alpha beta choice branch hunits] at he
    exact low_bridge_not_initial c branch k (congrArg Prod.fst he).symm

theorem lowWalk_matching_class_seed_count (c mu : ℕ) [NeZero c] [NeZero mu]
    (hc : 3 ≤ c) (hmu : 2 ≤ mu) (alpha beta : ZMod c → ZMod mu)
    (choice : ZMod c → Bool) (branch : ZMod c) (hunits : ∀i,IsUnit (beta i-alpha i))
    (v : ZMod c) :
    (walkSeedEdges (graph c mu alpha beta) (lowWalk c mu hc hmu alpha beta choice branch hunits).2.2 ∩
      edgeClass c mu alpha beta (v,0)).card=if v=branch+1 then 0 else 1 := by
  rw [walkSeed_inter_card_raw]
  unfold lowWalk
  rw [pairedBlock_walk_filtered_edge_count (graph c mu alpha beta) c mu (NeZero.pos c) (NeZero.pos mu)]
  by_cases hv : v=branch+1
  · subst v
    rw [low_initial_matching_class_filter c mu hc hmu alpha beta choice branch hunits]
    simp
  · obtain ⟨i,hi,_⟩ := exists_unique_low_bridge_index c branch v hv
    rw [← hi,low_matching_class_filter c mu hc hmu alpha beta choice branch hunits]
    rw [bridgeFiber_card]
    simp only [hi,if_neg hv]

#print axioms low_matching_class_filter
#print axioms low_initial_matching_class_filter
#print axioms lowWalk_matching_class_seed_count
end GillibertFairTraversal.CyclicTwoChoice
