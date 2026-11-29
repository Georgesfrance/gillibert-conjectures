import FairUniformWordMathlibBridge
import FairPairedQuaternionFamilyCore
import FairPairedAllSplitZero
import FairPairedQuaternionUniformFamily
import FairPairedQuaternionOddUniformFamily

namespace GillibertFairTraversal.PairedPhysicalCatalogue
open SimpleGraph PairedPrimeRouting

def coordinates (q : ℕ) : Physical q ≃ Fin 4 × Fin (3*q) × Bool where
  toFun x := (⟨x.val.1,x.property.1⟩,⟨x.val.2.1,x.property.2⟩,x.val.2.2)
  invFun x := ⟨(x.1.val,x.2.1.val,x.2.2),x.1.isLt,x.2.1.isLt⟩
  left_inv := by rintro ⟨⟨r,h,b⟩,hr,hh⟩; rfl
  right_inv := by rintro ⟨⟨r,hr⟩,⟨h,hh⟩,b⟩; rfl

noncomputable instance physicalFintype (q : ℕ) : Fintype (Physical q) :=
  Fintype.ofEquiv (Fin 4 × Fin (3*q) × Bool) (coordinates q).symm

theorem physical_card (m : ℕ) : Fintype.card (Physical (2*m)) = 48*m := by
  rw [Fintype.card_congr (coordinates (2*m))]
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  ring

theorem action_involutive (m j : ℕ) (hm : 0 < m) (quat : Bool)
    (x : Physical (2*m)) (a : Fin 3) :
    physicalStep (2*m) j (by omega) quat
      (physicalStep (2*m) j (by omega) quat x a) a = x :=
  physical_colours_involutive (by omega) j quat
    (by intro _; exact Nat.dvd_mul_right 2 m) x a

theorem action_ne (m j : ℕ) (hm : 0 < m) (quat : Bool)
    (x : Physical (2*m)) (a : Fin 3) :
    physicalStep (2*m) j (by omega) quat x a ≠ x := by
  intro h
  have hb := congrArg (fun v : Physical (2*m) => v.val.2.2) h
  change (!x.val.2.2) = x.val.2.2 at hb
  cases x.val.2.2 <;> simp_all

/-- The actual parameterized physical graph, for split(false) or quaternion(true). -/
def graph (m j : ℕ) (hm : 0 < m) (quat : Bool) : SimpleGraph (Physical (2*m)) :=
  UniformWordCatalogue.graph (physicalStep (2*m) j (by omega) quat)
    (action_involutive m j hm quat) (action_ne m j hm quat)

instance (m j : ℕ) (hm : 0 < m) (quat : Bool) : DecidableRel (graph m j hm quat).Adj :=
  fun x y => inferInstanceAs
    (Decidable (∃ a : Fin 3, physicalStep (2*m) j (by omega) quat x a = y))

theorem graph_adj_iff (m j : ℕ) (hm : 0 < m) (quat : Bool)
    (x y : Physical (2*m)) :
    (graph m j hm quat).Adj x y ↔ PhysicalAdj (2*m) j (by omega) quat x y := Iff.rfl

/-- Every certified split UniformFamily yields exact catalogue Fair, with
all paths and edge-incidence cardinalities supplied by the generic bridge. -/
theorem fair_of_split_uniform_family (m j : ℕ) (hm : 0 < m)
    (hU : PairedPrimitive.UniformFamily m j hm) : Fair (graph m j hm false) := by
  letI : Nonempty (Physical (2*m)) :=
    ⟨⟨(0,0,false),by decide,by change (0 : ℕ) < 3*(2*m); omega⟩⟩
  exact UniformWordCatalogue.fair_of_uniform_family
    (physicalStep (2*m) j (by omega) false)
    (action_involutive m j hm false) (action_ne m j hm false)
    (physicalStarts m) (physicalStarts_once m) hU

/-- The same bridge applies to quaternion families without any new enumeration. -/
theorem fair_of_quaternion_uniform_family (m j : ℕ) (hm : 0 < m)
    (hU : QuaternionPrimitive.UniformFamily m j hm) : Fair (graph m j hm true) := by
  letI : Nonempty (Physical (2*m)) :=
    ⟨⟨(0,0,false),by decide,by change (0 : ℕ) < 3*(2*m); omega⟩⟩
  exact UniformWordCatalogue.fair_of_uniform_family
    (physicalStep (2*m) j (by omega) true)
    (action_involutive m j hm true) (action_ne m j hm true)
    (physicalStarts m) (physicalStarts_once m) hU

#print axioms physical_card
#print axioms graph_adj_iff
#print axioms fair_of_split_uniform_family
#print axioms fair_of_quaternion_uniform_family

theorem fair_all_split_zero (m : ℕ) (hm : 0 < m) :
    Fair (graph m 0 hm false) :=
  fair_of_split_uniform_family m 0 hm
    (PairedPrimitive.all_split_zero_uniform_family m hm)

theorem fair_even_quaternion (m k : ℕ) (hm : 0 < m) (hodd : m % 2 = 1)
    (hc : Nat.Coprime m (1+3*k)) : Fair (graph m (2*k) hm true) :=
  fair_of_quaternion_uniform_family m (2*k) hm
    (QuaternionPrimitive.even_quaternion_uniform_family m k hm hodd hc)

theorem fair_odd_quaternion (m k : ℕ) (hm : 0 < m) (hodd : m % 2 = 1)
    (hc : Nat.Coprime m (5+6*k)) : Fair (graph m (2*k+1) hm true) :=
  fair_of_quaternion_uniform_family m (2*k+1) hm
    (QuaternionOddIntegration.odd_quaternion_uniform_family m k hm hodd hc)

#print axioms fair_all_split_zero
#print axioms fair_even_quaternion
#print axioms fair_odd_quaternion
end GillibertFairTraversal.PairedPhysicalCatalogue
