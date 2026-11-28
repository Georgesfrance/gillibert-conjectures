import FairDihedralOneSpokePath
import FairDihedralRimCycleCounts
import FairTwoBlockIndexCounts
import FairWalkSeedRawClassCount

/-! SOURCE ONLY. Actual LOW profiles, not supplied coverage hypotheses. -/
namespace GillibertFairTraversal.DihedralTwoCycle
open SimpleGraph
open CyclicVoltage OddGPCRT
noncomputable section

theorem reverse_consecutiveEdge {W : Type*} {N : ℕ} (hN : 2 ≤ N)
    (e : Fin N ≃ W) (j : Fin (N-1)) :
    consecutiveEdge (reverseOrder e) j=consecutiveEdge e (Fin.rev j) := by
  have hj := j.isLt
  have h0 : Fin.rev (⟨j.val,by omega⟩ : Fin N)=
      (⟨(Fin.rev j).val+1,by omega⟩ : Fin N) := by
    apply Fin.ext
    change N-(j.val+1)=(N-1-(j.val+1))+1
    omega
  have h1 : Fin.rev (⟨j.val+1,by omega⟩ : Fin N)=
      (⟨(Fin.rev j).val,by omega⟩ : Fin N) := by
    apply Fin.ext
    change N-(j.val+1+1)=N-1-(j.val+1)
    omega
  change s(e (Fin.rev ⟨j.val,by omega⟩),e (Fin.rev ⟨j.val+1,by omega⟩))=
    s(e ⟨(Fin.rev j).val,by omega⟩,e ⟨(Fin.rev j).val+1,by omega⟩)
  rw [h0,h1]
  exact Sym2.eq_swap

theorem reverse_predicate_count {W : Type*} {N : ℕ} (hN : 2 ≤ N)
    (e : Fin N ≃ W) (P : Sym2 W → Prop) [DecidablePred P] :
    (Finset.univ.filter fun j : Fin (N-1) => P (consecutiveEdge (reverseOrder e) j)).card=
      (Finset.univ.filter fun j : Fin (N-1) => P (consecutiveEdge e j)).card := by
  classical
  let E : Fin (N-1) ≃ Fin (N-1) :=
    { toFun := Fin.rev,invFun := Fin.rev,
      left_inv := by intro i; simp,
      right_inv := by intro i; simp }
  apply Finset.card_equiv E
  intro j
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact Iff.of_eq (congrArg P (reverse_consecutiveEdge hN e j))

variable (m : ℕ) [NeZero m] (hm : 2 ≤ m) (A B : ZMod m) (hAB : IsUnit (B-A))

include hm hAB

theorem lowVertexOrder_outer (c : Bool) (k : ℕ) (hk : k < m*2) :
    lowVertexOrder m hm A B hAB c ⟨k,by omega⟩=
      (false,reverseOrder (rimCutOrder m hm A B hAB false c) ⟨k,hk⟩) := by
  have hi : lowBlockIndex m (0 : Fin 2) (⟨k,hk⟩ : Fin (m*2))=
      (⟨k,by omega⟩ : Fin (m*4)) := by apply Fin.ext; rfl
  rw [← hi,lowVertexOrder_apply]
  rfl

theorem lowVertexOrder_inner (c : Bool) (k : ℕ) (hk : k < m*2) :
    lowVertexOrder m hm A B hAB c ⟨m*2+k,by omega⟩=
      (true,rimCutOrder m hm A B hAB true c ⟨k,hk⟩) := by
  have hi : lowBlockIndex m (1 : Fin 2) (⟨k,hk⟩ : Fin (m*2))=
      (⟨m*2+k,by omega⟩ : Fin (m*4)) := by apply Fin.ext; change k+(m*2)*1=m*2+k; omega
  rw [← hi,lowVertexOrder_apply]
  rfl

theorem lowWalk_predicate_count (c : Bool) (P : Sym2 (Vertex m) → Prop) [DecidablePred P] :
    (((lowWalk m hm A B hAB c).2.2.edges.toFinset).filter P).card=
      (Finset.univ.filter fun j : Fin (m*2-1) => P
        ((consecutiveEdge (reverseOrder (rimCutOrder m hm A B hAB false c)) j).map
          (fun h => (false,h)))).card+
      (if P s((false,DihedralGroup.r 0),(true,DihedralGroup.r 0)) then 1 else 0)+
      (Finset.univ.filter fun j : Fin (m*2-1) => P
        ((consecutiveEdge (rimCutOrder m hm A B hAB true c) j).map
          (fun h => (true,h)))).card := by
  classical
  let E := lowVertexOrder m hm A B hAB c
  let N := m*2
  let Q (i : Fin (2*N-1)) := P s(E ⟨i.val,by have := i.isLt; dsimp [N]; omega⟩,
    E ⟨i.val+1,by have := i.isLt; dsimp [N]; omega⟩)
  have hraw := enumerationWalk_filtered_edge_count (graph m A B) (by omega : 0 < m*4) E
    (lowVertexOrder_consecutive m hm A B hAB c) P
  have hcast : (Finset.univ.filter fun i : Fin (m*4-1) => P (consecutiveEdge E i)).card=
      (Finset.univ.filter Q).card := by
    apply Finset.card_equiv (finCongr (by dsimp [N]; omega : m*4-1=2*N-1))
    intro i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    rfl
  change ((enumerationWalk (graph m A B) (by omega : 0 < m*4) E
    (lowVertexOrder_consecutive m hm A B hAB c)).2.2.edges.toFinset.filter P).card = _
  rw [hraw,hcast,card_filter_two_blocks N (by dsimp [N]; omega) Q]
  have hfirst : (Finset.univ.filter fun j : Fin (N-1) => Q (firstBlockStep N (by dsimp [N]; omega) j))=
      (Finset.univ.filter fun j : Fin (N-1) => P
        ((consecutiveEdge (reverseOrder (rimCutOrder m hm A B hAB false c)) j).map
          (fun h => (false,h)))) := by
    apply Finset.filter_congr
    intro j _
    have hj := j.isLt
    dsimp only [Q,firstBlockStep,E]
    rw [lowVertexOrder_outer m hm A B hAB c j.val (by dsimp [N] at hj; omega),
      lowVertexOrder_outer m hm A B hAB c (j.val+1) (by dsimp [N] at hj; omega)]
    rfl
  have hsecond : (Finset.univ.filter fun j : Fin (N-1) => Q (secondBlockStep N (by dsimp [N]; omega) j))=
      (Finset.univ.filter fun j : Fin (N-1) => P
        ((consecutiveEdge (rimCutOrder m hm A B hAB true c) j).map (fun h => (true,h)))) := by
    apply Finset.filter_congr
    intro j _
    have hj := j.isLt
    dsimp only [Q,secondBlockStep,E,N]
    rw [lowVertexOrder_inner m hm A B hAB c j.val (by dsimp [N] at hj; omega)]
    have he : m*2+j.val+1=m*2+(j.val+1) := by omega
    simp only [he]
    rw [lowVertexOrder_inner m hm A B hAB c (j.val+1) (by dsimp [N] at hj; omega)]
    rfl
  have hmiddle : Q (middleBlockStep N (by dsimp [N]; omega)) ↔
      P s((false,DihedralGroup.r 0),(true,DihedralGroup.r 0)) := by
    dsimp only [Q,middleBlockStep,E,N]
    rw [lowVertexOrder_outer m hm A B hAB c (m*2-1) (by omega)]
    have he : m*2-1+1=m*2+0 := by omega
    simp only [he]
    rw [lowVertexOrder_inner m hm A B hAB c 0 (by omega),
      reverseOrder_last (by omega),rimCutOrder_first,rimCutOrder_first]
  rw [hfirst,hsecond]
  simp only [hmiddle]
  rfl

theorem raw_spoke_not_rim (b q : Bool) :
    s((false,DihedralGroup.r 0),(true,DihedralGroup.r 0)) ∉ rawRimClass m A B b q := by
  intro he
  have ht : spokeEdge m A B (DihedralGroup.r 0) ∈ rimClass m A B b q :=
    (typed_edge_mem_image_iff (graph m A B) _ _).mp he
  have hh := (mk_mem_rimClass_iff m A B b q
    (false,DihedralGroup.r 0) (true,DihedralGroup.r 0) (spoke_adj m A B _)).mp ht
  have hb : false=true := hh.1.trans hh.2.1.symm
  cases hb

theorem lowWalk_rim_count_with_cut (c b q : Bool) :
    ((walkSeedEdges (graph m A B) (lowWalk m hm A B hAB c).2.2) ∩ rimClass m A B b q).card+
      (if c=q then 1 else 0)=m := by
  classical
  have hsplit := lowWalk_predicate_count m hm A B hAB c
    (fun e => e ∈ rawRimClass m A B b q)
  have hreverse := reverse_predicate_count (by omega : 2 ≤ m*2)
    (rimCutOrder m hm A B hAB false c) (layerRimPredicate m A B false b q)
  have hout := cut_rim_predicate_count m hm A B hAB false c b q
  have hin := cut_rim_predicate_count m hm A B hAB true c b q
  have hbridge := raw_spoke_not_rim m hm A B hAB b q
  rw [walkSeed_inter_card_raw]
  change (((lowWalk m hm A B hAB c).2.2.edges.toFinset).filter
    fun e => e ∈ rawRimClass m A B b q).card+(if c=q then 1 else 0)=m
  change _ = _+ (if _ then 1 else 0)+_ at hsplit
  simp only [if_neg hbridge,Nat.add_zero] at hsplit
  dsimp only [layerRimPredicate] at hreverse
  try simp only [Finset.filter_congr_decidable] at hsplit hreverse
  have hreverseRaw :
      (Finset.univ.filter fun j : Fin (m*2-1) =>
        (consecutiveEdge (reverseOrder (rimCutOrder m hm A B hAB false c)) j).map
          (fun h => (false,h)) ∈ rawRimClass m A B b q).card =
      (Finset.univ.filter fun j : Fin (m*2-1) =>
        (consecutiveEdge (rimCutOrder m hm A B hAB false c) j).map
          (fun h => (false,h)) ∈ rawRimClass m A B b q).card := by
    convert hreverse using 1
    all_goals try congr 1
    all_goals try (apply congrArg Finset.card)
    all_goals try ext j
    all_goals simp
    all_goals
      first
      | rfl
      | constructor
        · intro h
          exact (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨Finset.mem_univ _,h⟩
        · intro h
          exact ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp h).2
  have hsplitForward := hsplit.trans (congrArg (fun z : ℕ => z +
    (Finset.univ.filter fun j : Fin (m*2-1) =>
      (consecutiveEdge (rimCutOrder m hm A B hAB true c) j).map
        (fun h => (true,h)) ∈ rawRimClass m A B b q).card) hreverseRaw)
  dsimp only [layerRimPredicate] at hout hin
  let O : ℕ := (Finset.univ.filter fun j : Fin (m*2-1) =>
    (consecutiveEdge (rimCutOrder m hm A B hAB false c) j).map
      (fun h => (false,h)) ∈ rawRimClass m A B b q).card
  let I : ℕ := (Finset.univ.filter fun j : Fin (m*2-1) =>
    (consecutiveEdge (rimCutOrder m hm A B hAB true c) j).map
      (fun h => (true,h)) ∈ rawRimClass m A B b q).card
  have ho : O+(if false=b ∧ c=q then 1 else 0)=(if false=b then m else 0) := by
    dsimp only [O]
    convert hout using 1
    all_goals try congr 1
    all_goals try (apply congrArg Finset.card)
    all_goals try ext j
    all_goals simp
    all_goals
      first
      | rfl
      | constructor
        · intro h
          exact (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨Finset.mem_univ _,h⟩
        · intro h
          exact ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp h).2
  have hi : I+(if true=b ∧ c=q then 1 else 0)=(if true=b then m else 0) := by
    dsimp only [I]
    convert hin using 1
    all_goals try congr 1
    all_goals try (apply congrArg Finset.card)
    all_goals try ext j
    all_goals simp
    all_goals
      first
      | rfl
      | constructor
        · intro h
          exact (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨Finset.mem_univ _,h⟩
        · intro h
          exact ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp h).2
  have hs : (((lowWalk m hm A B hAB c).2.2.edges.toFinset).filter
      fun e => e ∈ rawRimClass m A B b q).card=O+I := by
    dsimp only [O,I]
    convert hsplitForward using 1
    all_goals try congr 1
    all_goals try (apply congrArg Finset.card)
    all_goals try ext j
    all_goals simp
    all_goals
      first
      | rfl
      | constructor
        · intro h
          exact (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨Finset.mem_univ _,h⟩
        · intro h
          exact ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp h).2
  cases b <;> simp only [Bool.false_eq_true,Bool.true_eq_false,and_true,true_and,
    false_and,if_false,if_true,Nat.add_zero] at ho hi <;> omega

theorem lowWalk_rim_count_pair (b q : Bool) :
    ((walkSeedEdges (graph m A B) (lowWalk m hm A B hAB false).2.2) ∩ rimClass m A B b q).card+
      ((walkSeedEdges (graph m A B) (lowWalk m hm A B hAB true).2.2) ∩ rimClass m A B b q).card=2*m-1 := by
  have h0 := lowWalk_rim_count_with_cut m hm A B hAB false b q
  have h1 := lowWalk_rim_count_with_cut m hm A B hAB true b q
  cases q <;> simp at h0 h1 <;> omega

theorem lowWalk_spoke_seed_count (c : Bool) :
    ((walkSeedEdges (graph m A B) (lowWalk m hm A B hAB c).2.2) ∩ spokes m A B).card=1 := by
  classical
  let q := (lowWalk m hm A B hAB c).2.2
  have hset : (q.edges.toFinset.filter fun e => e ∈ (spokes m A B).image Subtype.val)=
      (q.edges.toFinset.filter fun e => e.map Prod.fst=s(false,true)) := by
    apply Finset.filter_congr
    intro e he
    have heq : e ∈ q.edges := List.mem_toFinset.mp he
    let f : (graph m A B).edgeSet := ⟨e,q.edges_subset_edgeSet heq⟩
    have hf := typed_edge_mem_image_iff (graph m A B) (spokes m A B) f
    change e ∈ (spokes m A B).image Subtype.val ↔ f ∈ spokes m A B at hf
    rw [hf]
    induction e using Sym2.ind with
    | _ x y =>
      exact (mk_mem_spokes_iff m A B x y (q.edges_subset_edgeSet heq)).trans
        (low_spoke_projection_iff x y).symm
  rw [walkSeed_inter_card_raw,hset]
  exact lowWalk_spoke_count m hm A B hAB c

theorem lowWalk_edgeClass_count_pair (c : ClassIndex) :
    ((walkSeedEdges (graph m A B) (lowWalk m hm A B hAB false).2.2) ∩ edgeClass m A B c).card+
      ((walkSeedEdges (graph m A B) (lowWalk m hm A B hAB true).2.2) ∩ edgeClass m A B c).card=
        match c with
        | none => 2
        | some _ => 2*m-1 := by
  cases c with
  | none => simp only [edgeClass,lowWalk_spoke_seed_count]
  | some c =>
    rcases c with ⟨b,q⟩
    exact lowWalk_rim_count_pair m hm A B hAB b q

#print axioms lowWalk_predicate_count
#print axioms lowWalk_rim_count_with_cut
#print axioms lowWalk_rim_count_pair
#print axioms lowWalk_spoke_seed_count
#print axioms lowWalk_edgeClass_count_pair
end
end GillibertFairTraversal.DihedralTwoCycle
