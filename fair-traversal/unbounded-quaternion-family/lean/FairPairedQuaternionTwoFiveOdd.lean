import FairPairedQuaternionFiniteQuotient

namespace GillibertFairTraversal.QuaternionTwoFive
open PairedPrimeRouting PairedPhysicalLift CyclicLift QuaternionPrimitive
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

def size (r s : Nat) := 2^(r+2)*5^(s+1)
theorem size_eq (r s : Nat) : size r s=20*(2^r*5^s) := by simp only [size,Nat.pow_succ]; grind
theorem size_ge (r s : Nat) : 20≤size r s := by
  have hp : 0<2^r*5^s := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  rw [size_eq]; omega

private def tour (i : Fin 8) := ["010101010121012121010101212101012101210121012121",
  "012021012121012021212021212021212021212021012121",
  "202102012021020120210201202102012021020120210201",
  "010101010201010101010201010101210101010101210201",
  "010101010201020101012102010101020101210102010201",
  "202101212101202102012021212021020120212120210201",
  "010101010121010101012101010121010101010121012121",
  "010120210201202121202120212021202101210102010201"][i.val]!
private def count (i : Fin 8) (c : Fin 3) : Nat :=
  ([[14,24,10],[10,18,20],[18,12,18],[22,21,5],[22,18,8],[14,15,19],[18,24,6],[16,15,17]] : List (List Nat))[i.val]![c.val]!
private def choose (g i : Fin 3) : Fin 8 :=
  Fin.ofNat _ (([[0,1,2],[3,4,5],[6,0,7]] : List (List Nat))[g.val]![i.val]!)
private def group (r : Fin 10) : Fin 3 := if r=0 then 1 else if r=5 then 2 else 0
private def slope (g i : Fin 3) : Nat :=
  ([[60,24,132],[6,12,54],[6,6,96]] : List (List Nat))[g.val]![i.val]!
private def intercept (g i : Fin 3) : Nat :=
  ([[1210,484,2626],[139,218,1083],[115,133,1912]] : List (List Nat))[g.val]![i.val]!
private def weight (g i : Fin 3) (n : Nat) := intercept g i+slope g i*n
private def freq (g i c : Fin 3) := count (choose g i) c
private def initial (g i c : Fin 3) := 20*freq g i c-(if c=1 then 1 else 0)
private def contribution (g i c : Fin 3) (n : Nat) :=
  weight g i n*(initial g i c+freq g i c*n)
private def tally (g c : Fin 3) (n : Nat) :=
  contribution g 0 c n+contribution g 1 c n+contribution g 2 c n
private def coef0 (g i c : Fin 3) := intercept g i*initial g i c
private def coef1 (g i c : Fin 3) := slope g i*initial g i c+intercept g i*freq g i c
private def coef2 (g i c : Fin 3) := slope g i*freq g i c
private def sum3 (f : Fin 3 → Nat) := f 0+f 1+f 2

private theorem balanced (g c : Fin 3) (n : Nat) : tally g c n=tally g 0 n := by
  have cert : ∀ g c : Fin 3,
      sum3 (fun i => coef0 g i c)=sum3 (fun i => coef0 g i 0) ∧
      sum3 (fun i => coef1 g i c)=sum3 (fun i => coef1 g i 0) ∧
      sum3 (fun i => coef2 g i c)=sum3 (fun i => coef2 g i 0) := by decide
  have expand (a : Fin 3) : tally g a n = sum3 (fun i => coef0 g i a)+
      sum3 (fun i => coef1 g i a)*n+sum3 (fun i => coef2 g i a)*n*n := by
    dsimp only [tally,contribution,weight,sum3,coef0,coef1,coef2]
    grind
  obtain ⟨h0,h1,h2⟩ := cert g c
  rw [expand,expand 0,h0,h1,h2]

private def order (i : Fin 8) : Nat := [0x2e89d44d24628607e4beeb4e34c5d656695e75c6da6588d03ecaeaa4a2481c61440c2040,
  0x2e89d44d24628d03ecad866aa4a25a6c81cc5dc75656695e7e4beeb4e3461440e0842040,
  0x2caa689d45669647de7565dc6da2481cc346144beeb4e3ecaea6588d04628600c20524c0,
  0x2caa689d44d24503ce34c5d6566964beeb6caea6588e28607de75c6da2481c61440c2040,
  0x2caa689e65544d24628607de964beeb6caea6588d03ce34c5d675c6da2481c61440c2040,
  0x2caa689d456695e7565dc6da2481cc34616eb4e3ecaea6588d04628607e4bc40c20524c0,
  0x2e89d44d24628607de75c6da6588d03ce34c5d6566964beeb6caeaa4a2481c61440c2040,
  0x2caa689e65544d24628607e495e7565dc6c825a66aad88d03ecb4e34c1c616ebc40c2040][i.val]!
private def pos (i : Fin 8) (k : Fin 48) := Fin.ofNat 48 (((order i) >>> (6*k.val))%64)
private def chartCheck (b : Fin 8) : Prop := pos b 0=0 ∧ (∀ i j,pos b i=pos b j → i=j) ∧
      (∀ z,∃ i,pos b i=z) ∧ ∀ i,physicalStep 2 1 (by decide) false
      (decode48 (pos b i)) (letter48 (tour b) i)=decode48 (pos b (next48 i))
private instance (b : Fin 8) : Decidable (chartCheck b) := by unfold chartCheck; infer_instance
private theorem chartCheck_0 : chartCheck 0 := by decide
private theorem chartCheck_1 : chartCheck 1 := by decide
private theorem chartCheck_2 : chartCheck 2 := by decide
private theorem chartCheck_3 : chartCheck 3 := by decide
private theorem chartCheck_4 : chartCheck 4 := by decide
private theorem chartCheck_5 : chartCheck 5 := by decide
private theorem chartCheck_6 : chartCheck 6 := by decide
private theorem chartCheck_7 : chartCheck 7 := by decide
private theorem chartCheck_all (i : Fin 8) : chartCheck i := by
  have cases := (by decide : ∀ b : Fin 8,b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7) i
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact chartCheck_0
  · exact chartCheck_1
  · exact chartCheck_2
  · exact chartCheck_3
  · exact chartCheck_4
  · exact chartCheck_5
  · exact chartCheck_6
  · exact chartCheck_7

private theorem chart (i : Fin 8) : ChartFor 1 (tour i) := by
  obtain ⟨h0,hi,hs,he⟩ := chartCheck_all i
  refine ⟨fun k => decode48 (pos i k),congrArg decode48 h0,?_,?_,he⟩
  · intro a b h
    apply hi
    simpa only [encode_decode48] using congrArg encode48 h
  · intro z
    obtain ⟨k,h⟩ := hs (encode48 z)
    exact ⟨k,(congrArg decode48 h).trans (decode_encode48 z)⟩

private def smallCheck (b : Fin 10) : Prop := ∀ i : Fin 3,
      let x := (digits (tour (choose (group b) i))).foldl (step 20 (2*b.val+1) false) origin
      x=(0,6*(x.2.1/6),false) ∧ Nat.Coprime 10 (x.2.1/6)
private instance (b : Fin 10) : Decidable (smallCheck b) := by unfold smallCheck; infer_instance
private theorem smallCheck_0 : smallCheck 0 := by decide
private theorem smallCheck_1 : smallCheck 1 := by decide
private theorem smallCheck_2 : smallCheck 2 := by decide
private theorem smallCheck_3 : smallCheck 3 := by decide
private theorem smallCheck_4 : smallCheck 4 := by decide
private theorem smallCheck_5 : smallCheck 5 := by decide
private theorem smallCheck_6 : smallCheck 6 := by decide
private theorem smallCheck_7 : smallCheck 7 := by decide
private theorem smallCheck_8 : smallCheck 8 := by decide
private theorem smallCheck_9 : smallCheck 9 := by decide
private theorem smallCheck_all (i : Fin 10) : smallCheck i := by
  have cases := (by decide : ∀ b : Fin 10,b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9) i
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact smallCheck_0
  · exact smallCheck_1
  · exact smallCheck_2
  · exact smallCheck_3
  · exact smallCheck_4
  · exact smallCheck_5
  · exact smallCheck_6
  · exact smallCheck_7
  · exact smallCheck_8
  · exact smallCheck_9

private def wordFacts (b : Fin 8) : Prop := List.ofFn (fun a => (letter48 (tour b) a).val)=digits (tour b) ∧
      profile (RowWord 1 (tour b))=[count b 0,count b 1,count b 2] ∧ (letter48 (tour b) 47).val=1
private instance (b : Fin 8) : Decidable (wordFacts b) := by unfold wordFacts; infer_instance
private theorem wordFacts_0 : wordFacts 0 := by decide
private theorem wordFacts_1 : wordFacts 1 := by decide
private theorem wordFacts_2 : wordFacts 2 := by decide
private theorem wordFacts_3 : wordFacts 3 := by decide
private theorem wordFacts_4 : wordFacts 4 := by decide
private theorem wordFacts_5 : wordFacts 5 := by decide
private theorem wordFacts_6 : wordFacts 6 := by decide
private theorem wordFacts_7 : wordFacts 7 := by decide
private theorem wordFacts_all (i : Fin 8) : wordFacts i := by
  have cases := (by decide : ∀ b : Fin 8,b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7) i
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact wordFacts_0
  · exact wordFacts_1
  · exact wordFacts_2
  · exact wordFacts_3
  · exact wordFacts_4
  · exact wordFacts_5
  · exact wordFacts_6
  · exact wordFacts_7

theorem all_odd_parameters (r s j : Nat) (hj : j%2=1) :
    UniformFamily (size r s) j (by have := size_ge r s; omega) := by
  let m := size r s
  have hm : 20≤m := size_ge r s
  have em : m=20*(2^r*5^s) := size_eq r s
  let n := m-20
  let rem : Fin 10 := ⟨j%20/2,by omega⟩
  have hr : j%20=2*rem.val+1 := by dsimp [rem]; omega
  let g := group rem
  let w := fun i => openWord m (tour (choose g i))
  have support : m ∣ 10^(r+2+(s+1)) := by
    rw [Nat.pow_add]
    exact Nat.mul_dvd_mul ((Nat.pow_dvd_pow_iff (n:=r+2) (by omega)).2 (by decide : 2 ∣ 10))
      ((Nat.pow_dvd_pow_iff (n:=s+1) (by omega)).2 (by decide : 5 ∣ 10))
  have seeds (i : Fin 3) := QuaternionFiniteQuotient.lift_seed_of_quotient 10 m _ j (by decide)
    (by omega) (by omega) ⟨2*(2^r*5^s),by omega⟩ support false (by dsimp; omega)
    (tour (choose g i)) _ _ _ (hj ▸ chart _) (wordFacts_all _).1 (wordFacts_all _).2.1 (wordFacts_all _).2.2 (by
      change ∃ t, (digits (tour (choose g i))).foldl (step 20 (j%20) false) origin=(0,6*t,false) ∧ _
      rw [hr]; exact ⟨_,smallCheck_all rem i⟩)
  let family := [(weight g 0 n,w 0),(weight g 1 n,w 1),(weight g 2 n,w 2)]
  have positive : ∀ g i : Fin 3,0<intercept g i ∧ ∀ c,0<initial g i c ∧ 0<freq g i c := by decide
  have wt (i : Fin 3) : 0<weight g i n := by have := (positive g i).1; dsimp [weight]; omega
  have cnt (i c : Fin 3) : (w i).count c=initial g i c+freq g i c*n := by
    have h := seeds i
    have pc := (positive g i).2 c
    have eq : m=n+20 := by dsimp [n]; omega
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
end GillibertFairTraversal.QuaternionTwoFive