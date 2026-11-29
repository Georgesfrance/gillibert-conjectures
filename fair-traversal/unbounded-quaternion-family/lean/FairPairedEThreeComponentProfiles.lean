import FairPairedEThreeComponentLabels
import FairPairedEThreeComponentWordCounts

namespace GillibertFairTraversal.PairedPhysicalLift.EThreeComponent
open PairedPrimeRouting CyclicLift

theorem shifted_zero (n : Nat) (hn : 0<n) (a : Fin n) :
    intTranslate n hn (a.val : Int) ⟨0,hn⟩=a := by
  rw [intTranslate_nat]
  apply Fin.ext
  change (0+a.val)%n=a.val
  simp only [Nat.zero_add,Nat.mod_eq_of_lt a.isLt]

/-- The three arc words below label the actual consecutive vertices of
the selected Hamilton path; both intervening edges have colour M=2. -/
theorem physical_E_three_coloured_blocks (L k : Nat) (hL : 0<L) (hc : Nat.Coprime L (1+16*k)) :
    ∃ p : Fin (3*(L*48)) → Physical (2*(3*L)),
      (∀ i j,p i=p j → i=j) ∧ (∀ z,∃ i,p i=z) ∧
      (∀ (i : Fin (3*(L*48))) (hi : i.val+1<3*(L*48)),
        PhysicalAdj (2*(3*L)) (6*k) (by omega) false (p i) (p ⟨i.val+1,hi⟩)) ∧
      (∀ (r : Fin 3) (t : Fin (L*48)) (ht : t.val+1<L*48),
        physicalStep (2*(3*L)) (6*k) (by omega) false (p (flatten (r,t)))
          (rowLetter r (fmod 48 (t.val+(port r).val) (by decide)))=
          p (flatten (r,⟨t.val+1,ht⟩))) ∧
      (∀ (r : Fin 3) (hr : r.val+1<3),
        physicalStep (2*(3*L)) (6*k) (by omega) false
          (p (flatten (r,⟨L*48-1,by omega⟩))) 2=
          p (flatten (⟨r.val+1,hr⟩,⟨0,by omega⟩))) ∧
      profile (pathWord L)=[42*L-1,54*L-2,48*L+2] ∧
      (pathWord L).length=3*(L*48)-1 := by
  obtain ⟨p,hinj,honto,hadj,hfirst,hlast,a,hrep⟩ := physical_E_three_component_route L k hL hc
  have hport (r : Fin 3) : (a r).val%48=(port r).val := by
    apply selected_port_remainder L k hL r (a r)
    have hh := hfirst r
    rw [hrep] at hh
    simpa only [splicePort,shifted_zero] using hh
  refine ⟨p,hinj,honto,hadj,?_,?_,path_word_profile L hL,path_word_length L hL⟩
  · intro r t ht
    rw [hrep,hrep]
    exact routed_arc_label L k hL r (a r) (hport r) t ht
  · intro r hr
    have hi : (flatten (r,(⟨L*48-1,by omega⟩ : Fin (L*48)))).val+1<3*(L*48) := by
      have hh := Nat.mul_lt_mul_of_pos_right hr (show 0<L*48 by omega)
      rw [Nat.add_mul,Nat.one_mul] at hh
      change r.val*(L*48)+(L*48-1)+1<3*(L*48)
      omega
    have hn : (⟨(flatten (r,(⟨L*48-1,by omega⟩ : Fin (L*48)))).val+1,hi⟩ : Fin (3*(L*48)))=
        flatten ((⟨r.val+1,hr⟩ : Fin 3),(⟨0,by omega⟩ : Fin (L*48))) := by
      apply Fin.ext
      change r.val*(L*48)+(L*48-1)+1=(r.val+1)*(L*48)+0
      rw [Nat.add_mul,Nat.one_mul]
      omega
    apply bridge_label L k hL r hr _ _ (hlast r) (hfirst ⟨r.val+1,hr⟩)
    exact hn ▸ hadj _ hi

#print axioms physical_E_three_coloured_blocks
end GillibertFairTraversal.PairedPhysicalLift.EThreeComponent
