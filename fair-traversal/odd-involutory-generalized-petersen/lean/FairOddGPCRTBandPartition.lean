import FairOddGPCRTCycles

namespace GillibertFairTraversal.OddGPCRT

abbrev GlobalTripleBand (q s : ℕ) :=
  Band (2*q+3) s (fun x => x=0 ∨ x=1 ∨ x= -1)

abbrev GlobalPairBand (q s : ℕ) (j : Fin q) :=
  Band (2*q+3) s (fun x =>
    x=((2*(j.val+1) : ℕ) : ZMod (2*q+3)) ∨
      x=((2*(j.val+1) : ℕ) : ZMod (2*q+3))+1)

theorem partition_cast_val (q a : ℕ) (ha : a<2*q+3) :
    (a : ZMod (2*q+3)).val=a := by
  have : NeZero (2*q+3) := ⟨by omega⟩
  simp only [ZMod.val_natCast,Nat.mod_eq_of_lt ha]

theorem partition_neg_one (q : ℕ) :
    (-1 : ZMod (2*q+3))=((2*q+2 : ℕ) : ZMod (2*q+3)) := by
  have h : ((2*q+2 : ℕ) : ZMod (2*q+3))+1=0 := by
    calc
      _ = ((2*q+3 : ℕ) : ZMod (2*q+3)) := by push_cast; ring
      _ = 0 := ZMod.natCast_self _
  linear_combination -h

theorem triple_residue_value (q : ℕ) (x : ZMod (2*q+3))
    (hx : x=0 ∨ x=1 ∨ x= -1) :
    x.val=0 ∨ x.val=1 ∨ x.val=2*q+2 := by
  rcases hx with rfl | rfl | rfl
  · exact Or.inl (partition_cast_val q 0 (by omega))
  · exact Or.inr (Or.inl (partition_cast_val q 1 (by omega)))
  · rw [partition_neg_one]
    exact Or.inr (Or.inr (partition_cast_val q _ (by omega)))

theorem pair_residue_value (q : ℕ) (j : Fin q) (x : ZMod (2*q+3))
    (hx : x=((2*(j.val+1) : ℕ) : ZMod (2*q+3)) ∨
      x=((2*(j.val+1) : ℕ) : ZMod (2*q+3))+1) :
    x.val=2*(j.val+1) ∨ x.val=2*(j.val+1)+1 := by
  have hj := j.isLt
  rcases hx with rfl | rfl
  · exact Or.inl (partition_cast_val q _ (by omega))
  · right
    have he : ((2*(j.val+1) : ℕ) : ZMod (2*q+3))+1=
        ((2*(j.val+1)+1 : ℕ) : ZMod (2*q+3)) := by push_cast; ring
    rw [he]
    exact partition_cast_val q _ (by omega)

def globalBandInclusion (q s : ℕ) :
    GlobalTripleBand q s ⊕ (Σ j : Fin q,GlobalPairBand q s j) → Vertex (2*q+3) s
  | Sum.inl v => v.val
  | Sum.inr v => v.2.val

theorem globalBandInclusion_injective (q s : ℕ) :
    Function.Injective (globalBandInclusion q s) := by
  intro u v huv
  cases u with
  | inl u =>
    cases v with
    | inl v =>
      exact congrArg Sum.inl (Subtype.ext huv)
    | inr v =>
      obtain ⟨j,v⟩ := v
      have hu := triple_residue_value q u.val.2.1 u.property
      have hv := pair_residue_value q j v.val.2.1 v.property
      have he := congrArg (fun z : Vertex (2*q+3) s => z.2.1.val) huv
      have hj := j.isLt
      change u.val.2.1.val=v.val.2.1.val at he
      omega
  | inr u =>
    obtain ⟨i,u⟩ := u
    cases v with
    | inl v =>
      have hu := pair_residue_value q i u.val.2.1 u.property
      have hv := triple_residue_value q v.val.2.1 v.property
      have he := congrArg (fun z : Vertex (2*q+3) s => z.2.1.val) huv
      have hi := i.isLt
      change u.val.2.1.val=v.val.2.1.val at he
      omega
    | inr v =>
      obtain ⟨j,v⟩ := v
      have hu := pair_residue_value q i u.val.2.1 u.property
      have hv := pair_residue_value q j v.val.2.1 v.property
      have he := congrArg (fun z : Vertex (2*q+3) s => z.2.1.val) huv
      change u.val.2.1.val=v.val.2.1.val at he
      have hij : i=j := by apply Fin.ext; omega
      subst j
      have huv' : u=v := Subtype.ext huv
      subst v
      rfl

theorem globalBandInclusion_surjective (q s : ℕ) :
    Function.Surjective (globalBandInclusion q s) := by
  have : NeZero (2*q+3) := ⟨by omega⟩
  intro v
  let x := v.2.1
  have hbound : x.val<2*q+3 := ZMod.val_lt x
  have hcast : ((x.val : ℕ) : ZMod (2*q+3))=x := ZMod.natCast_zmod_val x
  by_cases hzero : x.val=0
  · refine ⟨Sum.inl ⟨v,Or.inl ?_⟩,rfl⟩
    change x=0
    simpa only [hzero,Nat.cast_zero] using hcast.symm
  by_cases hone : x.val=1
  · refine ⟨Sum.inl ⟨v,Or.inr (Or.inl ?_)⟩,rfl⟩
    change x=1
    simpa only [hone,Nat.cast_one] using hcast.symm
  by_cases hlast : x.val=2*q+2
  · refine ⟨Sum.inl ⟨v,Or.inr (Or.inr ?_)⟩,rfl⟩
    change x= -1
    rw [partition_neg_one]
    simpa only [hlast] using hcast.symm
  let j : Fin q := ⟨(x.val-2)/2,by omega⟩
  have hpair : x.val=2*(j.val+1) ∨ x.val=2*(j.val+1)+1 := by
    dsimp [j]
    omega
  refine ⟨Sum.inr ⟨j,⟨v,?_⟩⟩,rfl⟩
  change x=((2*(j.val+1) : ℕ) : ZMod (2*q+3)) ∨
    x=((2*(j.val+1) : ℕ) : ZMod (2*q+3))+1
  rcases hpair with h | h
  · left
    simpa only [h] using hcast.symm
  · right
    simpa only [h,Nat.cast_add,Nat.cast_one] using hcast.symm

noncomputable def globalBandPartitionEquiv (q s : ℕ) :
    GlobalTripleBand q s ⊕ (Σ j : Fin q,GlobalPairBand q s j) ≃ Vertex (2*q+3) s :=
  Equiv.ofBijective (globalBandInclusion q s)
    ⟨globalBandInclusion_injective q s,globalBandInclusion_surjective q s⟩

@[simp] theorem globalBandPartitionEquiv_inl (q s : ℕ) (v : GlobalTripleBand q s) :
    globalBandPartitionEquiv q s (Sum.inl v)=v.val := rfl

@[simp] theorem globalBandPartitionEquiv_inr (q s : ℕ)
    (j : Fin q) (v : GlobalPairBand q s j) :
    globalBandPartitionEquiv q s (Sum.inr ⟨j,v⟩)=v.val := rfl

#print axioms globalBandPartitionEquiv
end GillibertFairTraversal.OddGPCRT
