import FairPairedQuaternionBoundaryCharts
import FairPairedQuaternionUpperBalance

namespace GillibertFairTraversal.QuaternionBoundaryCut
open PairedPrimeRouting PairedPhysicalLift CyclicLift QuaternionPrimitive QuaternionSingleTwo QuaternionUpperBalance

private theorem profile_cut (i : Fin 2) (m : Nat) (hm : 0<m) :
    profile ((openWord m (word i)).map Fin.val)=
      [16*m-(if i=0 then 1 else 0),green i*m,blue i*m-(if i=0 then 0 else 1)] := by
  have wrap : fmod 48 (m*48-1) (by decide)=(47 : Fin 48) := Fin.ext (by
    change (m*48-1)%48=47; omega)
  have split : RowWord m (word i)=(openWord m (word i)).map Fin.val++[cut i] := by
    unfold RowWord openWord PairedPrimitive.openWord
    conv => lhs; rw [show m*48=(m*48-1)+1 by omega,List.range_succ,List.map_append]
    simp only [List.map_cons,List.map_nil,wrap,(dataFacts i).2.2.1,List.map_map,Function.comp_def]
  have h := row_profile _ _ _ _ (dataFacts i).2.1 m
  rw [split] at h
  rcases (by decide : ∀ i : Fin 2,i=0 ∨ i=1) i with rfl|rfl <;>
    simp [profile,cut,red,green,blue,List.count_append] at h ⊢ <;> omega

theorem uniform_of_boundary_cuts (n j : Nat) (odd : n%2=1) (hj : j%2=1)
    (cop : ∀ i : Fin 2,Nat.Coprime n (a i+b i*(j:Int)).natAbs) :
    UniformFamily (2*n) j (by omega) := by
  let m := 2*n
  have hm : 0<m := by dsimp [m]; omega
  let w := fun i => openWord m (word i)
  have seed (i : Fin 2) : SeedProfile m j hm (w i) (16*m-(if i=0 then 1 else 0))
       (green i*m) (blue i*m-(if i=0 then 0 else 1)) := by
    obtain ⟨l,_,_,v,t⟩ := dataFacts i
    apply seed_from_open_profile n j odd _ _ _ _ _ _ _ (hj ▸ chart i) l (profile_cut i m hm) v t _ (cop i)
    rcases (by decide : ∀ i : Fin 2,i=0 ∨ i=1) i with rfl|rfl <;> simp [a,b,ht] <;> omega
  have s : SeedProfile m j hm (w 0) (16*m-1) (18*m) (14*m) := by simpa [green,blue] using seed 0
  have t : SeedProfile m j hm (w 1) (16*m) (12*m) (20*m-1) := by simpa [green,blue] using seed 1
  let x := 4*m-1
  let y := 2*m-1
  let upper := [(x,w 0),(y,w 1)]
  apply uniform_of_upper_collection m j hm (by dsimp [m]; omega) upper
  · intro z hz
    simp only [upper,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl <;> dsimp only [x,y] <;> omega
  · intro z hz
    simp only [upper,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    · exact s.1
    · exact t.1
  · simp [countAt,upper,s.2.1,s.2.2.2,t.2.1,t.2.2.2]
    have h1 : x+1=4*m := by dsimp [x]; omega
    have h2 : y+1=2*m := by dsimp [y]; omega
    have h3 : 16*m-1+1=16*m := by omega
    have h4 : 20*m-1+1=20*m := by omega
    grind only
  · simp [countAt,upper,s.2.1,s.2.2.1,t.2.1,t.2.2.1]
    have h1 : x+1=4*m := by dsimp [x]; omega
    have h2 : y+1=2*m := by dsimp [y]; omega
    have h3 : 16*m-1+1=16*m := by omega
    have gap : x*(16*m-1)+y*(16*m)+(6*m-1)=x*(18*m)+y*(12*m) := by
      have h4 : 6*m-1+1=6*m := by omega
      grind only
    omega

private theorem unit_at (n j : Nat) (odd : n%2=1) (v : Int) (cong : (n:Int) ∣ (j:Int)-v)
    (i : Fin 2) (k : Nat) (power : (a i+b i*v).natAbs=2^k) :
    Nat.Coprime n (a i+b i*(j:Int)).natAbs := by
  let d := Nat.gcd n (a i+b i*(j:Int)).natAbs
  have dn : d ∣ n := Nat.gcd_dvd_left _ _
  have dl : (d:Int) ∣ a i+b i*(j:Int) := Int.natAbs_dvd_natAbs.mp (Nat.gcd_dvd_right _ _)
  have ds : (d:Int) ∣ (j:Int)-v := Int.dvd_trans (show (d:Int) ∣ (n:Int) from Int.natAbs_dvd_natAbs.mp dn) cong
  obtain ⟨x,hx⟩ := dl
  obtain ⟨y,hy⟩ := ds
  have dd : (d:Int) ∣ a i+b i*v := ⟨x-b i*y,by grind only⟩
  have dw := Int.natAbs_dvd_natAbs.mpr dd
  rw [power] at dw
  have cn : Nat.Coprime 2 n := by change Nat.gcd 2 n=1; rw [Nat.gcd_rec,odd]; simp
  have one := Nat.dvd_gcd dn dw
  rw [cn.symm.pow_right k] at one
  exact Nat.eq_one_of_dvd_one one

theorem uniform_of_signed_one (n j : Nat) (odd : n%2=1) (hj : j%2=1)
    (h : (n:Int) ∣ (j:Int)-1 ∨ (n:Int) ∣ (j:Int)+1) : UniformFamily (2*n) j (by omega) := by
  apply uniform_of_boundary_cuts n j odd hj
  intro i
  rcases h with h|h
  · exact unit_at n j odd 1 h i 4 ((by decide : ∀ i : Fin 2,(a i+b i*1).natAbs=2^4) i)
  · exact unit_at n j odd (-1) (by simpa using h) i (if i=0 then 2 else 3)
      ((by decide : ∀ i : Fin 2,(a i+b i*(-1)).natAbs=2^(if i=0 then 2 else 3)) i)

#print axioms uniform_of_signed_one
#print axioms uniform_of_boundary_cuts
end GillibertFairTraversal.QuaternionBoundaryCut