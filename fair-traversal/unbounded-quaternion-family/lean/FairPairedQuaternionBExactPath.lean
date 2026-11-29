import FairPairedQuaternionBBackwardLabels

namespace GillibertFairTraversal.QuaternionBBackwardPath
open PairedPrimeRouting PairedPhysicalLift PairedBRowChart PairedBackwardArc CyclicLift PairedBBackwardPath

theorem quaternion_B_exact_path_of_parameters {d L u : Nat} (m j : Nat) (hm : 0<m) (heven : m%2=0)
    (hd : 0<d) (hL : 0<L) (hsize : 2*m=d*L) (hvoltage : 2+3*j=d*u)
    (hc : Nat.Coprime L u) (mirror : Bool) :
    ∃ p : Fin (d*(L*24)) → Physical (2*m),
      (∀ i k,p i=p k → i=k) ∧ (∀ z,∃ i,p i=z) ∧
      (∀ (i : Fin (d*(L*24))) (hi : i.val+1<d*(L*24)),∃ c : Fin 3,
        (Bchain mirror (L-1) (d-1))[i.val]?=some c.val ∧
        physicalStep (2*m) j (by omega) true (p i) c=p ⟨i.val+1,hi⟩) := by
  obtain ⟨a,p,hraw,hinj,honto,_,hbridge,hrep⟩ :=
    quaternion_B_backward_path m j hm heven hd hL hsize hvoltage hc mirror
  have hport (r : Fin d) : (a r).val%24=Bport r.val :=
    B_selected_port_remainder m j hm hd hL hsize mirror r (a r) (hraw r)
  have hrow (r : Fin d) (t : Fin (L*24)) (ht : t.val+1<L*24) :
      physicalStep (2*m) j (by omega) true (p (flatten (r,t))) (backLetter mirror r.val t.val)=
        p (flatten (r,⟨t.val+1,ht⟩)) := by
    rw [hrep,hrep]
    exact B_arc_label m j hm hd hL hsize hvoltage mirror r (a r) t (hport r) ht
  refine ⟨p,hinj,honto,?_⟩
  intro i hi
  let x := decode (by omega : 0<L*24) i
  have hf : flatten x=i := flatten_decode (by omega) i
  have hv : x.1.val*(L*24)+x.2.val=i.val := congrArg Fin.val hf
  have hL1 : L-1+1=L := by omega
  by_cases ht : x.2.val+1<L*24
  · refine ⟨backLetter mirror x.1.val x.2.val,?_,?_⟩
    · rw [←hv]
      have hh := Bchain_get_row mirror (L-1) (d-1) x.1.val x.2.val
        (by have := x.1.isLt; omega) (by simpa only [hL1] using ht)
      simpa only [hL1] using hh
    · have hn : flatten (x.1,(⟨x.2.val+1,ht⟩ : Fin (L*24)))=
          (⟨i.val+1,hi⟩ : Fin (d*(L*24))) := by
        apply Fin.ext
        change x.1.val*(L*24)+(x.2.val+1)=i.val+1
        omega
      have hh := hrow x.1 x.2 ht
      rw [hf,hn] at hh
      exact hh
  · have hl : x.2.val=L*24-1 := by have := x.2.isLt; omega
    have hr : x.1.val+1<d := by
      apply Classical.byContradiction
      intro hn
      have hh : x.1.val+1=d := by have := x.1.isLt; omega
      have hp : d*(L*24)=x.1.val*(L*24)+L*24 :=
        (congrArg (fun n => n*(L*24)) hh.symm).trans (Nat.succ_mul _ _)
      omega
    refine ⟨1,?_,?_⟩
    · rw [←hv,hl]
      change (Bchain mirror (L-1) (d-1))[x.1.val*(L*24)+(L*24-1)]?=some 1
      have hh := Bchain_get_bridge mirror (L-1) (d-1) x.1.val (by omega)
      simpa only [hL1] using hh
    · have hs : x.2=(⟨L*24-1,by omega⟩ : Fin (L*24)) := Fin.ext hl
      have hn : flatten ((⟨x.1.val+1,hr⟩ : Fin d),(⟨0,by omega⟩ : Fin (L*24)))=
          (⟨i.val+1,hi⟩ : Fin (d*(L*24))) := by
        apply Fin.ext
        change (x.1.val+1)*(L*24)+0=i.val+1
        rw [Nat.add_mul,Nat.one_mul]
        omega
      have hh := hbridge x.1 hr
      rw [←hs,hf,hn] at hh
      exact hh

def BPathWord (m j : Nat) (mirror : Bool) : List Nat :=
  let d := Nat.gcd (2*m) (2+3*j)
  Bchain mirror ((2*m)/d-1) (d-1)

/-- Both actual quaternion mirrors, for arbitrary positive even m
and arbitrary j. The factorization and all routing ports are constructed. -/
theorem arbitrary_quaternion_B_exact_path (m j : Nat) (hm : 0<m) (heven : m%2=0) (mirror : Bool) :
    ∃ p : Fin (48*m) → Physical (2*m),
      (∀ i k,p i=p k → i=k) ∧ (∀ z,∃ i,p i=z) ∧
      (∀ (i : Fin (48*m)) (hi : i.val+1<48*m),∃ c : Fin 3,
        (BPathWord m j mirror)[i.val]?=some c.val ∧
        physicalStep (2*m) j (by omega) true (p i) c=p ⟨i.val+1,hi⟩) ∧
      profile (BPathWord m j mirror)=
        (if mirror then [18*m-Nat.gcd (2*m) (2+3*j),12*m+Nat.gcd (2*m) (2+3*j)-1,18*m]
        else [18*m,12*m+Nat.gcd (2*m) (2+3*j)-1,18*m-Nat.gcd (2*m) (2+3*j)]) ∧
      (BPathWord m j mirror).length=48*m-1 := by
  obtain ⟨d,L,u,hdg,hd,hL,hsize,hvoltage,hc⟩ :=
    nonprimitive_parameters (2*m) (2+3*j) (by omega)
  have hLd : L=(2*m)/d := Nat.eq_div_of_mul_eq_right (by omega) hsize.symm
  have hword : BPathWord m j mirror=Bchain mirror (L-1) (d-1) := by
    simp only [BPathWord,←hdg,←hLd]
  obtain ⟨p,hinj,honto,hstep⟩ := quaternion_B_exact_path_of_parameters m j hm heven hd hL hsize hvoltage hc mirror
  have hN : d*(L*24)=48*m := by
    rw [←Nat.mul_assoc,←hsize]
    omega
  let p' := fun i : Fin (48*m) => p (Fin.cast hN.symm i)
  refine ⟨p',?_,?_,?_,?_,?_⟩
  · intro i k he
    have hh := congrArg (fun z : Fin (d*(L*24)) => z.val) (hinj _ _ he)
    exact Fin.ext hh
  · intro z
    obtain ⟨i,hi⟩ := honto z
    exact ⟨Fin.cast hN i,hi⟩
  · intro i hi
    obtain ⟨c,hc,hs⟩ := hstep (Fin.cast hN.symm i) (by simpa only [Fin.val_cast,hN] using hi)
    exact ⟨c,by simpa only [hword,Fin.val_cast] using hc,hs⟩
  · rw [hword]
    have hh := B_chain_profiles (L-1) (d-1)
    dsimp only at hh
    rw [show L-1+1=L by omega,show d-1+1=d by omega] at hh
    rw [←hsize] at hh
    cases mirror
    · rw [hh.1]
      simp only [Bool.false_eq_true,if_false]
      rw [←hdg]
      simp only [List.cons.injEq,and_true]
      exact ⟨by omega,by omega,by omega⟩
    · rw [hh.2]
      simp only [if_true]
      rw [←hdg]
      simp only [List.cons.injEq,and_true]
      exact ⟨by omega,by omega,by omega⟩
  · rw [hword,Bchain_length,show L-1+1=L by omega,show d-1+1=d by omega]
    rw [hN]

#print axioms quaternion_B_exact_path_of_parameters
#print axioms arbitrary_quaternion_B_exact_path
end GillibertFairTraversal.QuaternionBBackwardPath
