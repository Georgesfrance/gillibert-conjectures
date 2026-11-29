import FairPairedPrimitiveSeeds

namespace GillibertFairTraversal.PairedPrimitive
open PairedPrimeRouting MatchingWord

theorem seed_of_exact_word {m j n a b c : Nat} (hm : 0<m) (hn : 0<n)
    (raw : List Nat) (len : raw.length=n-1) (hp : profile raw=[a,b,c])
    (p : Fin n → Physical (2*m)) (hi : ∀ i k,p i=p k → i=k) (hs : ∀ v,∃ i,p i=v)
    (edge : ∀ (i : Fin n) (h : i.val+1<n), ∃ col : Fin 3, raw[i.val]?=some col.val ∧
      physicalStep (2*m) j (by omega) false (p i) col=p ⟨i.val+1,h⟩) :
    SeedProfile m j hm (raw.map (Fin.ofNat 3)) a b c := by
  let w := raw.map (Fin.ofNat 3)
  have length_eq : w.length=raw.length := List.length_map _
  have hlen : w.length+1=n := by omega
  have atIndex (i : Nat) (h : i<w.length) :
      (w[i]).val=raw[i]'(by omega) ∧ physicalStep (2*m) j (by omega) false
        (p ⟨i,by omega⟩) w[i]=p ⟨i+1,by omega⟩ := by
    obtain ⟨col,hcol,he⟩ := edge ⟨i,by omega⟩ (show i+1<n by omega)
    change raw[i]?=some col.val at hcol
    rw [List.getElem?_eq_getElem (by omega),Option.some.injEq] at hcol
    have eqn : w[i]=col := by
      apply Fin.ext
      simp only [w,List.getElem_map,hcol]
      exact Nat.mod_eq_of_lt col.isLt
    rw [eqn,hcol]
    exact ⟨rfl,he⟩
  have valWord : w.map Fin.val=raw := by
    apply List.ext_getElem
    · simp [w]
    · intro i h₁ _
      rw [List.getElem_map]
      exact (atIndex i (by simpa only [List.length_map] using h₁)).1
  refine ⟨⟨p ⟨0,hn⟩,indexed_seed_replay hn _ w hlen p hi hs (fun i h => (atIndex i h).2)⟩,?_⟩
  rw [←valWord] at hp
  simp only [profile,List.cons.injEq,and_true] at hp
  exact ⟨(value_count w 0).symm.trans hp.1,(value_count w 1).symm.trans hp.2.1,
    (value_count w 2).symm.trans hp.2.2⟩

#print axioms seed_of_exact_word
end GillibertFairTraversal.PairedPrimitive
