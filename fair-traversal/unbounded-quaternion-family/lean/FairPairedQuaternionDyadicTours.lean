import FairPairedQuaternionPowersOfTwo
import FairPairedQuaternionDyadicMix
import FairPairedQuaternionPrimePowers

namespace GillibertFairTraversal.QuaternionDyadicTours
open PairedPrimeRouting PairedPhysicalLift CyclicLift QuaternionPrimitive
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

def word (i : Fin 3) :=
  if i=0 then "010201010102012101010201020101010101020102010121"
  else if i=1 then "212021212021010120210121012021012101202101012021"
  else "202102012021020120210201202102012021020120210201"

private def pos (i : Fin 3) (k : Fin 48) := Fin.ofNat 48
  (code 2 (((digits (word i)).take k.val).foldl (step 2 1 false) origin))

theorem chart (i : Fin 3) : ChartFor 1 (word i) := by
  have cert : ∀ b : Fin 3, pos b 0=0 ∧ (∀ i j,pos b i=pos b j → i=j) ∧
      (∀ z,∃ i,pos b i=z) ∧ ∀ i,physicalStep 2 1 (by decide) false
      (decode48 (pos b i)) (letter48 (word b) i)=decode48 (pos b (next48 i)) := by decide
  obtain ⟨h0,hi,hs,he⟩ := cert i
  refine ⟨fun k => decode48 (pos i k),congrArg decode48 h0,?_,?_,he⟩
  · intro a b h
    apply hi
    simpa only [encode_decode48] using congrArg encode48 h
  · intro z
    obtain ⟨k,h⟩ := hs (encode48 z)
    exact ⟨k,(congrArg decode48 h).trans (decode_encode48 z)⟩

def A (i : Fin 3) := if i=0 then 22 else if i=1 then 14 else 18
def B (i : Fin 3) := if i=2 then 12 else 18
def Cnt (i : Fin 3) := if i=0 then 8 else if i=1 then 16 else 18

private theorem projected_return (m j : Nat) (hm : 0<m) (h4 : m%4=0) (hj : j%2=1)
    (i : Fin 3) :
    let v := (digits (word i)).foldl (step (2*m) j true) origin
    project 4 v=(0,6,false) ∧ v.2.1<6*m := by
  have central : (if true then 3*(2*m)/2 else 0)%12 = (if false then 6 else 0)%12 := by
    dsimp; omega
  have fold (w : List Nat) (x : Vertex) (hx : x.2.1<6*m) :
      project 4 (w.foldl (step (2*m) j true) x) = w.foldl (step 4 (j%4) false) (project 4 x) ∧
      (w.foldl (step (2*m) j true) x).2.1<6*m := by
    induction w generalizing x with
    | nil => exact ⟨rfl,hx⟩
    | cons c w ih =>
      obtain ⟨e,bound⟩ := ih (step (2*m) j true x c) (by
        change _%(3*(2*m))<6*m
        rw [show 3*(2*m)=6*m by omega]
        exact Nat.mod_lt _ (by omega : 0<6*m))
      rw [physical_step_projects (q₀:=4) (q:=2*m) ⟨m/2,by omega⟩ (by omega)
        (by decide) j true false central] at e
      exact ⟨e,bound⟩
  have finite : ∀ a : Fin 3,∀ n : Fin 2,
      (digits (word a)).foldl (step 4 (2*n.val+1) false) origin=(0,6,false) := by decide
  obtain ⟨e,h⟩ := fold (digits (word i)) origin (by change 0<6*m; omega)
  refine ⟨e.trans ?_,h⟩
  change (digits (word i)).foldl (step 4 (j%4) false) origin=_
  rcases (show j%4=1 ∨ j%4=3 by omega) with k|k
  · rw [k]; exact finite i 0
  · rw [k]; exact finite i 1

theorem lifted_seeds (r j : Nat) (hj : j%2=1) (i : Fin 3) :
    let m := 2^(r+2)
    SeedProfile m j (Nat.pow_pos (by decide)) (openWord m (word i))
      (A i*m) (B i*m-1) (Cnt i*m) := by
  intro m
  have hm : 0<m := Nat.pow_pos (by decide)
  have size : m=2^r*4 := by simp [m,Nat.pow_succ,Nat.mul_assoc]
  let v := (digits (word i)).foldl (step (2*m) j true) origin
  let u := v.2.1/6
  obtain ⟨h,lt⟩ := projected_return m j hm (by omega) hj i
  change (v.1,v.2.1%12,v.2.2)=(0,6,false) at h
  have row := congrArg Prod.fst h
  have height := congrArg (fun z : Vertex => z.2.1) h
  have side := congrArg (fun z : Vertex => z.2.2) h
  dsimp only at row height side
  change v.2.1<6*m at lt
  have hu : u%2=1 := by dsimp only [u]; omega
  have cop : Nat.Coprime m u := by
    apply Nat.Coprime.pow_left
    change Nat.gcd 2 u=1
    rw [Nat.gcd_rec,hu]; simp
  have ret : v=(0,(6*u)%(6*m),false) := by
    have he : 6*u=v.2.1 := by dsimp only [u]; omega
    exact Prod.ext row (Prod.ext (by rw [he,Nat.mod_eq_of_lt lt]) side)
  have letters : ∀ a : Fin 3,List.ofFn (fun k => (letter48 (word a) k).val)=digits (word a) := by decide
  obtain ⟨p,hi,hs,he⟩ := QuaternionSplitBase.quaternion_tour_open_path_of_residue (word i) m j u hm
    (by omega) cop (hj ▸ chart i) (letters i) ret
  have counts : ∀ a : Fin 3, profile (RowWord 1 (word a))=[A a,B a,Cnt a] ∧
      (letter48 (word a) 47).val=1 := by decide
  exact lift_seed m j hm (word i) _ _ _ p hi hs he
    (open_profile (word i) _ _ _ m hm (counts i).1 (counts i).2)

theorem odd_parameter (r j : Nat) (hj : j%2=1) :
    UniformFamily (2^(r+2)) j (Nat.pow_pos (by decide)) :=
  uniform_of_three_odd_seeds _ _ _ _ _ _
    (lifted_seeds r j hj 0) (lifted_seeds r j hj 1) (lifted_seeds r j hj 2)

theorem all_dyadic_parameters (r j : Nat) :
    UniformFamily (2^r) j (Nat.pow_pos (by decide)) := by
  by_cases h : j%2=0
  · simpa only [show 2*(j/2)=j by omega] using QuaternionParameterClasses.power_two_even_parameter r (j/2)
  have hj : j%2=1 := by omega
  cases r with
  | zero =>
    have h := QuaternionOddIntegration.odd_quaternion_uniform_family 1 (j/2) (by decide)
      (by decide) (by simp)
    simpa only [show 2*(j/2)+1=j by omega,Nat.pow_zero] using h
  | succ r =>
    cases r with
    | zero => exact QuaternionParameterClasses.all_parameters_at_two j
    | succ r => exact odd_parameter r j hj

/-- Every prime power, including powers of two, with unrestricted parameter. -/
theorem all_prime_power_parameters (p r j : Nat) (hp : QuaternionPrimePowers.Prime p) :
    UniformFamily (p^r) j (Nat.pow_pos (by have := hp.1; omega)) := by
  by_cases ho : p%2=1
  · exact QuaternionPrimePowers.all_parameters_uniform_family p r j hp ho
  have div : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
  rcases hp.2 2 div with h|h
  · omega
  · subst p
    exact all_dyadic_parameters r j

#print axioms all_dyadic_parameters
#print axioms all_prime_power_parameters
#print axioms odd_parameter
#print axioms lifted_seeds
end GillibertFairTraversal.QuaternionDyadicTours