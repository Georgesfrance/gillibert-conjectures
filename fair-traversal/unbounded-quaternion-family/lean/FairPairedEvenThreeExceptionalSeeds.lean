import FairPairedEvenThreeExceptionalTours

namespace GillibertFairTraversal.PairedPrimeRouting.EvenThreeExceptional
open PairedPhysicalLift CyclicLift QuaternionRoute QuaternionMixedRoute
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

def positiveUnit (L j : Nat) := (4+5*j+5*L)/2
def negativeUnit (L j : Nat) (w : Bool) :=
  if w then 1+10*(j/3)+5*L else 1+8*(j/3)+4*L

theorem positive_seed (L j : Nat) (odd : L%2=1) (hj : j%2=1)
    (hc : Nat.Coprime L (positiveUnit L j)) :
    ∃ w,QuaternionPrimitive.SeedProfile (2*L) j (by omega) w (28*L+1) (48*L-2) (20*L) := by
  have hL : 0<L := by omega
  have cb : (3*(2*(2*L))/2)%6=0 := by omega
  have cq : (3*(2*(2*L))/2)%12=(3*4/2)%12 := by omega
  have bf := base_facts 0
  have bs : ∀ i,physicalStep 2 (j%2) (by decide) false (base 0 i) (letter48 (word 0) i)=base 0 (next48 i) := by
    rw [hj]
    exact bf.2.2.2
  have ret : (digits (word 0)).foldl (step (2*(2*L)) j true) origin=
      (0,(6*(2*positiveUnit L j))%(6*(2*L)),false) := by
    rw [physical_returns (2*L) j (by omega) (by omega) 0]
    have e : (if (0:Fin 3)=0 then 4+5*j+5*(2*L/2) else if (0:Fin 3)=1 then 3+10*j+5*(2*L) else 3+8*j+4*(2*L))=
        2*positiveUnit L j := by simp only [if_true,positiveUnit]; omega
    rw [e]
  have chords : ∀ (r : Fin 2) (hr : r.val+1<2),
      physicalStep 4 (j%4) (by decide) true
        (mixedQuotient (by decide) true j (base 0) (word 0) id positiveBack
          (r,intTranslate 48 (by decide) (-1) (startIndex positiveBack positivePort r)))
        (positiveJoin r)=
        mixedQuotient (by decide) true j (base 0) (word 0) id positiveBack
          (⟨r.val+1,hr⟩,startIndex positiveBack positivePort ⟨r.val+1,hr⟩) := by
    intro r hr
    rcases (show j%4=1 ∨ j%4=3 by omega) with h|h
    · simpa [mixedQuotient,quotientComponentChart,h] using positive_chords 0 r hr
    · simpa [mixedQuotient,quotientComponentChart,h] using positive_chords 1 r hr
  apply seed_of_split_base_canonical_route (d:=2) (L:=L) (by decide) hL true cb cq
    (positiveUnit L j) j hc (word 0) (base 0) bf.1 bf.2.1 bf.2.2.1 bs (letters 0) ret
    id (fun _ _ h => h) (fun r => ⟨r,rfl⟩) positiveBack positivePort positiveJoin chords
    (baseCount 0) (rotated_counts 0)
  · change (28*L+1)+_=(2*L)*14+_
    rw [positive_counts.1 0,positive_counts.2 0]
    simp; omega
  · change (48*L-2)+_=(2*L)*24+_
    rw [positive_counts.1 1,positive_counts.2 1]
    simp; omega
  · change (20*L)+_=(2*L)*10+_
    rw [positive_counts.1 2,positive_counts.2 2]
    simp; omega

theorem negative_seed (L j : Nat) (hL : 0<L) (even : L%2=0) (hj : j%2=1)
    (h3 : 3 ∣ j) (w : Bool)
    (hc : Nat.Coprime L (if w then 1+10*(j/3) else 1+8*(j/3))) :
    ∃ v,QuaternionPrimitive.SeedProfile (3*L) j (by omega) v
      ((if w then 10 else 14)*(3*L)) (54*L-1) ((if w then 20 else 16)*(3*L)) := by
  have phase : j%6=3 := by have := Nat.mod_eq_zero_of_dvd h3; omega
  have ej : j=3*(j/3) := by have := Nat.mod_eq_zero_of_dvd h3; omega
  have cb : (3*(2*(3*L))/2)%6=0 := by omega
  have cq : (3*(2*(3*L))/2)%18=0 := by omega
  have bf := base_facts (negativeWord w)
  have bs : ∀ i,physicalStep 2 (j%2) (by decide) false (base (negativeWord w) i)
      (letter48 (word (negativeWord w)) i)=base (negativeWord w) (next48 i) := by
    rw [hj]
    exact bf.2.2.2
  have hu : Nat.Coprime L (negativeUnit L j w) := by
    cases w <;> simp only [negativeUnit,Bool.false_eq_true,if_false,if_true] at hc ⊢ <;>
      simpa only [Nat.coprime_iff_gcd_eq_one,Nat.gcd_add_mul_right_right] using hc
  have ret : (digits (word (negativeWord w))).foldl (step (2*(3*L)) j true) origin=
      (0,(6*(3*negativeUnit L j w))%(6*(3*L)),false) := by
    rw [physical_returns (3*L) j (by omega) (by omega) (negativeWord w)]
    have e : (if negativeWord w=0 then 4+5*j+5*(3*L/2) else if negativeWord w=1 then 3+10*j+5*(3*L) else 3+8*j+4*(3*L))=
        3*negativeUnit L j w := by
      cases w <;> simp only [negativeWord,negativeUnit,Bool.false_eq_true,if_false,if_true,
        show (1:Fin 3)≠0 by decide,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;> omega
    rw [e]
  have chords : ∀ (r : Fin 3) (hr : r.val+1<3),
      physicalStep 6 (j%6) (by decide) false
        (mixedQuotient (by decide) false j (base (negativeWord w)) (word (negativeWord w))
          (negativeOwner w) (negativeBack w)
          (r,intTranslate 48 (by decide) (-1) (startIndex (negativeBack w) (negativePort w) r)))
        (negativeJoin w r)=
        mixedQuotient (by decide) false j (base (negativeWord w)) (word (negativeWord w))
          (negativeOwner w) (negativeBack w)
          (⟨r.val+1,hr⟩,startIndex (negativeBack w) (negativePort w) ⟨r.val+1,hr⟩) := by
    intro r hr
    simpa only [mixedQuotient,quotientComponentChart,phase,show 3%6=3 by decide] using negative_chords w r hr
  obtain ⟨cuts,joins,oi,os⟩ := negative_counts w
  apply seed_of_split_base_canonical_route (d:=3) (L:=L) (by decide) hL false cb cq
    (negativeUnit L j w) j hu (word (negativeWord w)) (base (negativeWord w))
    bf.1 bf.2.1 bf.2.2.1 bs (letters _) ret (negativeOwner w) oi os
    (negativeBack w) (negativePort w) (negativeJoin w) chords (baseCount (negativeWord w)) (rotated_counts _)
  all_goals
    first | rw [cuts 0,joins 0] | rw [cuts 1,joins 1] | rw [cuts 2,joins 2]
    cases w <;> simp [baseCount,negativeWord] <;> omega

#print axioms positive_seed
#print axioms negative_seed
end GillibertFairTraversal.PairedPrimeRouting.EvenThreeExceptional
