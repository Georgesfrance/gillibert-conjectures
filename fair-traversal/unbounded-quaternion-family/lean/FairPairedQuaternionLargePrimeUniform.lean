import FairPairedQuaternionLargePrimeSeeds

namespace GillibertFairTraversal.QuaternionLargePrime
open PairedPrimeRouting QuaternionPrimitive
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

private def slope (g : Fin 4) (i : Fin 3) : Nat :=
  ([[60,102,126],[54,6,156],[6,18,156],[12,42,18]] : List (List Nat))[g.val]![i.val]!
private def intercept (g : Fin 4) (i : Fin 3) : Nat :=
  ([[1210,2057,2493],[1071,139,3110],[115,375,3110],[242,847,351]] : List (List Nat))[g.val]![i.val]!
private def weight (g : Fin 4) (i : Fin 3) (n : Nat) := intercept g i+slope g i*n
private def freq (g : Fin 4) (i c : Fin 3) := colourCount (tour g i) c
private def initial (g : Fin 4) (i c : Fin 3) := 20*freq g i c-(if c=1 then 1 else 0)
private def contribution (g : Fin 4) (i c : Fin 3) (n : Nat) :=
  weight g i n*(initial g i c+freq g i c*n)
private def tally (g : Fin 4) (c : Fin 3) (n : Nat) :=
  contribution g 0 c n+contribution g 1 c n+contribution g 2 c n
private def coef0 (g : Fin 4) (i c : Fin 3) := intercept g i*initial g i c
private def coef1 (g : Fin 4) (i c : Fin 3) := slope g i*initial g i c+intercept g i*freq g i c
private def coef2 (g : Fin 4) (i c : Fin 3) := slope g i*freq g i c
private def sum3 (f : Fin 3 → Nat) := f 0+f 1+f 2

private theorem balanced (g : Fin 4) (c : Fin 3) (n : Nat) : tally g c n=tally g 0 n := by
  have cert : ∀ (g : Fin 4) (c : Fin 3),
      sum3 (fun i => coef0 g i c)=sum3 (fun i => coef0 g i 0) ∧
      sum3 (fun i => coef1 g i c)=sum3 (fun i => coef1 g i 0) ∧
      sum3 (fun i => coef2 g i c)=sum3 (fun i => coef2 g i 0) := by decide
  have expand (a : Fin 3) : tally g a n = sum3 (fun i => coef0 g i a)+
      sum3 (fun i => coef1 g i a)*n+sum3 (fun i => coef2 g i a)*n*n := by
    dsimp only [tally,contribution,weight,sum3,coef0,coef1,coef2]
    grind
  obtain ⟨h0,h1,h2⟩ := cert g c
  rw [expand,expand 0,h0,h1,h2]

theorem all_odd_parameters (p r s j : Nat) (prime : QuaternionPrimePowers.Prime p)
    (hp : 19<p) (hj : j%2=1) :
    UniformFamily (size p r s) j (size_pos p r s (by omega)) := by
  let m := size p r s
  have em : m=4*p*(2^r*p^s) := size_eq p r s
  have hm : 20≤m := by
    have pos : 0<2^r*p^s := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega))
    have he := Nat.le_mul_of_pos_right (4*p) pos
    omega
  let n := m-20
  obtain ⟨g,ok⟩ := select_group p j prime hp hj
  let w := fun i => openWord m (word (tour g i))
  have seeds (i : Fin 3) := seed p r s j prime hj (tour g i) (ok i).1 (ok i).2
  let family := [(weight g 0 n,w 0),(weight g 1 n,w 1),(weight g 2 n,w 2)]
  have positive : ∀ (g : Fin 4) (i : Fin 3),0<intercept g i ∧ ∀ c,0<initial g i c ∧ 0<freq g i c := by decide
  have wt (i : Fin 3) : 0<weight g i n := by have := (positive g i).1; dsimp [weight]; omega
  have cnt (i c : Fin 3) : (w i).count c=initial g i c+freq g i c*n := by
    have h := seeds i
    have pc := (positive g i).2 c
    have eq : size p r s=n+20 := by change m=n+20; dsimp only [n]; omega
    have cs := (by decide : ∀ a : Fin 3,a=0 ∨ a=1 ∨ a=2) c
    rcases cs with rfl|rfl|rfl
    all_goals dsimp only [w,initial,freq] at pc ⊢
    · rw [h.2.1,eq,Nat.mul_add]; simp; grind
    · rw [h.2.2.1,eq,Nat.mul_add]; simp; grind
    · rw [h.2.2.2,eq,Nat.mul_add]; simp; grind
  have bal (c : Fin 3) : (family.map (fun z => z.1*z.2.count c)).sum=tally g 0 n := by
    rw [←balanced g c n]
    simp only [family,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,cnt,
      tally,contribution,Nat.add_assoc]
  have full := quaternion_family_incidence m j (by omega) family _ bal (by
    intro z hz
    simp only [family,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    · exact (seeds 0).1
    · exact (seeds 1).1
    · exact (seeds 2).1)
  have pk : 0<contribution g 0 0 n := Nat.mul_pos (wt 0) (by have := ((positive g 0).2 0).1; omega)
  refine ⟨family,2*tally g 0 n,by dsimp only [tally]; omega,by simp [family],?_,full.1,full.2⟩
  intro z hz
  simp only [family,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact wt 0
  · exact wt 1
  · exact wt 2

#print axioms all_odd_parameters
end GillibertFairTraversal.QuaternionLargePrime