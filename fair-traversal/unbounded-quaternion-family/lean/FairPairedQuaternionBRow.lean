import FairPairedBRowChart
import FairPairedQuaternionBJoins

namespace GillibertFairTraversal.QuaternionBRowChart
open PairedPrimeRouting PairedPhysicalLift CyclicLift PairedBRowChart

theorem prefix_injective {b : Nat} (m j : Nat) (hm : 0<m) (hb : 0<b)
    (letter : Fin b → Fin 3) (n : Nat) : ∀ x y : Physical (2*m),
    physicalPrefix (2*m) j (by omega) true hb letter x n=
      physicalPrefix (2*m) j (by omega) true hb letter y n → x=y := by
  induction n with
  | zero => intro x y h; exact h
  | succ n ih =>
    intro x y h
    have hh := congrArg (fun z => physicalStep (2*m) j (by omega) true z (letter (fmod b n hb))) h
    simp only [physicalPrefix,physical_colours_involutive (by omega) j true (fun _ => ⟨m,rfl⟩)] at hh
    exact ih _ _ hh

theorem prefix_surjective {b : Nat} (m j : Nat) (hm : 0<m) (hb : 0<b)
    (letter : Fin b → Fin 3) (n : Nat) : ∀ z : Physical (2*m),
    ∃ x,physicalPrefix (2*m) j (by omega) true hb letter x n=z := by
  induction n with
  | zero => intro z; exact ⟨z,rfl⟩
  | succ n ih =>
    intro z
    obtain ⟨x,hx⟩ := ih (physicalStep (2*m) j (by omega) true z (letter (fmod b n hb)))
    refine ⟨x,?_⟩
    rw [physicalPrefix,hx]
    exact physical_colours_involutive (by omega) j true (fun _ => ⟨m,rfl⟩) z _

def Brow (m j : Nat) (hm : 0<m) (mirror : Bool) (x : Fin (2*m) × Fin 24) : Physical (2*m) :=
  physicalPrefix (2*m) j (by omega) true (by decide : 0<24) (letter24 mirror) (start24 x.1) x.2.val

theorem Brow_projects (m j : Nat) (hm : 0<m) (mirror : Bool) (x : Fin (2*m) × Fin 24) :
    physicalProject (by decide : 0<1) (Brow m j hm mirror x)=base24 mirror x.2 := by
  unfold Brow
  rw [physicalPrefix_projects (Nat.one_dvd _) (by omega) (by decide) (by decide : 0<24)
    j true false (by change (3*(2*m)/2)%3=0; omega),start24_projects,Nat.mod_one]
  exact base24_is_prefix mirror x.2

theorem Brow_injective (m j : Nat) (hm : 0<m) (mirror : Bool) : ∀ x y,
    Brow m j hm mirror x=Brow m j hm mirror y → x=y := by
  rintro ⟨a,i⟩ ⟨b,k⟩ he
  have hh := congrArg (physicalProject (by decide : 0<1)) he
  rw [Brow_projects,Brow_projects] at hh
  have hi := base24_injective mirror i k hh
  subst k
  have hs := prefix_injective m j hm (by decide : 0<24) (letter24 mirror) i.val _ _ he
  exact Prod.ext (start24_injective _ _ hs) rfl

theorem Brow_surjective (m j : Nat) (hm : 0<m) (mirror : Bool) : ∀ z,∃ x,Brow m j hm mirror x=z := by
  intro z
  obtain ⟨i,hi⟩ := base24_surjective mirror (physicalProject (by decide : 0<1) z)
  obtain ⟨x,hx⟩ := prefix_surjective m j hm (by decide : 0<24) (letter24 mirror) i.val z
  have hp : physicalProject (by decide : 0<1) x=zeroPhysical 1 (by decide) := by
    apply PairedBRowChart.prefix_injective 1 0 (by decide) (by decide : 0<24) (letter24 mirror) i.val
    have he := congrArg (physicalProject (by decide : 0<1)) hx
    rw [physicalPrefix_projects (Nat.one_dvd _) (by omega) (by decide) (by decide : 0<24)
      j true false (by change (3*(2*m)/2)%3=0; omega),Nat.mod_one] at he
    exact he.trans hi.symm |>.trans (base24_is_prefix mirror i).symm
  obtain ⟨owner,ho⟩ := start24_of_project_zero x hp
  exact ⟨(owner,i),(congrArg (fun x => physicalPrefix (2*m) j (by omega) true (by decide : 0<24)
    (letter24 mirror) x i.val) ho).trans hx⟩

private theorem prefix_raw_take {b : Nat} (m j : Nat) (hm : 0<m) (hb : 0<b)
    (letter : Fin b → Fin 3) (start : Physical (2*m)) (n : Nat) (hn : n≤b) :
    (physicalPrefix (2*m) j (by omega) true hb letter start n).val=
      ((List.ofFn (fun i => (letter i).val)).take n).foldl (step (2*m) j true) start.val := by
  rw [physicalPrefix_eq_fold_take (2*m) j (by omega) true hb letter start n hn]
  have hf : ∀ (w : List (Fin 3)) (x : Physical (2*m)),
      (w.foldl (physicalStep (2*m) j (by omega) true) x).val=(w.map Fin.val).foldl (step (2*m) j true) x.val := by
    intro w
    induction w with
    | nil => intro x; rfl
    | cons c cs ih => intro x; exact ih (physicalStep (2*m) j (by omega) true x c)
  rw [hf,List.map_take,List.map_ofFn]
  rfl

theorem Brow_matches_Bstart (m j : Nat) (hm : 0<m) (mirror : Bool) (z : Int) (i : Fin 24) :
    (Brow m j hm mirror (intTranslate (2*m) (by omega) z ⟨0,by omega⟩,i)).val=
      ((chosenWord mirror).take i.val).foldl (step (2*m) j true) (Bstart m z) := by
  unfold Brow
  rw [prefix_raw_take m j hm (by decide : 0<24) (letter24 mirror) _ i.val (Nat.le_of_lt i.isLt),
    letter24_word,start24_matches_Bstart m hm z]

theorem rawStep_shift3 (q j t : Nat) (x : Vertex) (c : Nat) :
    step q j true (rawShift3 q t x) c=rawShift3 q t (step q j true x c) := by
  obtain ⟨r,h,b⟩ := x
  have hp : ((h+3*t)%(3*q))%3=h%3 := by
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 3 q),Nat.add_mod]
    simp
  unfold step rawShift3
  dsimp only
  rw [hp]
  congr 2
  simp only [Nat.add_assoc,Nat.mod_add_mod]
  congr 1
  omega

theorem physicalStep_shift3 (q j : Nat) (hq : 0<q) (t : Nat) (x : Physical q) (c : Fin 3) :
    physicalStep q j hq true (shift3 q hq t x) c=shift3 q hq t (physicalStep q j hq true x c) :=
  Subtype.ext (rawStep_shift3 q j t x.val c.val)

theorem physicalPrefix_shift3 {b : Nat} (q j : Nat) (hq : 0<q) (hb : 0<b)
    (letter : Fin b → Fin 3) (t : Nat) (start : Physical q) (n : Nat) :
    physicalPrefix q j hq true hb letter (shift3 q hq t start) n=
      shift3 q hq t (physicalPrefix q j hq true hb letter start n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [physicalPrefix,ih,physicalStep_shift3]; rfl

#print axioms Brow_injective
#print axioms Brow_surjective
#print axioms Brow_matches_Bstart
#print axioms physicalPrefix_shift3
end GillibertFairTraversal.QuaternionBRowChart
