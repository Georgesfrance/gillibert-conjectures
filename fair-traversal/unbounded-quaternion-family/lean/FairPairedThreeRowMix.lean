import FairPairedPrimitiveUniformFamily
import FairPairedExactWordSeed
import FairPairedCThreeComponentExactPath

namespace GillibertFairTraversal.PairedPrimitive
open PairedPrimeRouting PairedPhysicalLift.CThreeComponent

private theorem weights (L d : Nat) (hL : 0<L) (hd : d≤6*L) :
    let c := (36*L+2-3*d)*(6*L+3)
    let e := (36*L+2-3*d)*(42*L+1)
    let b := 432*L*L+8-48*L
    let k := c*(66*L-1)+e*(42*L-1)+b*(54*L)+b*(54*L-d)
    0<c ∧ 0<e ∧ 0<b ∧ 0<k ∧
    c*(54*L+2)+e*(54*L-2)+b*(36*L+d-1)+b*(36*L+d-1)=k ∧
    c*(24*L-2)+e*(48*L+2)+b*(54*L-d)+b*(54*L)=k := by
  dsimp only
  have pos : 0<(36*L+2-3*d)*(6*L+3) := Nat.mul_pos (by omega) (by omega)
  have sq : L ≤ L*L := by simpa using (Nat.mul_le_mul_left L hL)
  have sq' : 432*L*L=432*(L*L) := Nat.mul_assoc _ _ _
  have big : 48*L ≤ 432*L*L+8 := by omega
  have pk := Nat.mul_pos pos (show 0<66*L-1 by omega)
  refine ⟨pos,Nat.mul_pos (by omega) (by omega),by omega,by omega,?_,?_⟩
  all_goals
    apply Int.ofNat_inj.mp
    simp only [Int.natCast_sub (show 3*d≤36*L+2 by omega),Int.natCast_sub big,
      Int.natCast_sub (show 1≤66*L by omega),Int.natCast_sub (show 1≤42*L by omega),
      Int.natCast_sub (show 2≤54*L by omega),Int.natCast_sub (show 1≤36*L+d by omega),
      Int.natCast_sub (show 2≤24*L by omega),Int.natCast_sub (show d≤54*L by omega),
      Int.natCast_add,Int.natCast_mul,Int.natCast_one]
    grind

theorem three_row_family_of_E (L j : Nat) (hL : 0<L) (hj : j%6=0) (v : List (Fin 3))
    (hv : SeedProfile (3*L) j (by omega) v (42*L-1) (54*L-2) (48*L+2)) :
    UniformFamily (3*L) j (by omega) := by
  obtain ⟨p,hi,hs,he,hp,hl⟩ := physical_C_three_component_exact_path_of_mod L j hL hj
  let u := (pathWord L).map (Fin.ofNat 3)
  have hu : SeedProfile (3*L) j (by omega) u (66*L-1) (54*L+2) (24*L-2) :=
    seed_of_exact_word (by omega) (by omega) _ hl hp p hi hs he
  let d := Nat.gcd (2*(3*L)) (2+3*j)
  let lo := typedB (3*L) j false
  let mir := typedB (3*L) j true
  have hb : SeedProfile (3*L) j (by omega) lo (54*L) (36*L+d-1) (54*L-d) := by
    simpa only [lo,d,Bool.false_eq_true,if_false,←Nat.mul_assoc] using low_seed (3*L) j (by omega) false
  have hr : SeedProfile (3*L) j (by omega) mir (54*L-d) (36*L+d-1) (54*L) := by
    simpa only [mir,d,if_true,←Nat.mul_assoc] using low_seed (3*L) j (by omega) true
  let c := (36*L+2-3*d)*(6*L+3)
  let e := (36*L+2-3*d)*(42*L+1)
  let b := 432*L*L+8-48*L
  let k := c*(66*L-1)+e*(42*L-1)+b*(54*L)+b*(54*L-d)
  have bound : d≤2*(3*L) := Nat.gcd_le_left _ (by omega)
  have mix := weights L d hL (by omega)
  change 0<c ∧ 0<e ∧ 0<b ∧ 0<k ∧ _=k ∧ _=k at mix
  let fam := [(c,u),(e,v),(b,lo),(b,mir)]
  have bal (a : Fin 3) : (fam.map (fun z => z.1*z.2.count a)).sum=k := by
    have h : a=0 ∨ a=1 ∨ a=2 := by
      rcases (show a.val=0 ∨ a.val=1 ∨ a.val=2 by omega) with h|h|h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    rcases h with rfl|rfl|rfl
    all_goals
      simp only [fam,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
        hu.2.1,hu.2.2.1,hu.2.2.2,hv.2.1,hv.2.2.1,hv.2.2.2,
        hb.2.1,hb.2.2.1,hb.2.2.2,hr.2.1,hr.2.2.1,hr.2.2.2,←Nat.add_assoc]
    · rfl
    · exact mix.2.2.2.2.1
    · exact mix.2.2.2.2.2
  have full := split_hamilton_family_incidence (3*L) j (by omega) fam k bal (by
    intro z hz
    simp only [fam,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact hu.1
    · exact hv.1
    · exact hb.1
    · exact hr.1)
  refine ⟨fam,2*k,by have := mix.2.2.2.1; omega,by simp [fam],?_,full.1,full.2⟩
  intro z hz
  simp only [fam,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact mix.1
  · exact mix.2.1
  · exact mix.2.2.1
  · exact mix.2.2.1

#print axioms three_row_family_of_E
end GillibertFairTraversal.PairedPrimitive
