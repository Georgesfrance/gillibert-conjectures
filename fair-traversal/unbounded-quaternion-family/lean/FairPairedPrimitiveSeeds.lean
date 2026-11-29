import FairPairedCOpenPath
import FairPairedEOpenPath
import FairPairedPathIncidence
import FairPairedPrimitiveProfileMix

namespace GillibertFairTraversal.PairedPrimitive
open PairedPrimeRouting PairedPhysicalLift CyclicLift MatchingWord

def SeedProfile (m j : Nat) (hm : 0<m) (w : List (Fin 3)) (a b c : Nat) : Prop :=
  let f := physicalStep (2*m) j (by omega) false
  (∃ s, (w.scanl f s).Nodup ∧ ∀ x, x ∈ w.scanl f s) ∧
    w.count 0=a ∧ w.count 1=b ∧ w.count 2=c

def openWord (m : Nat) (s : String) :=
  (List.range (m*48-1)).map fun i => letter48 s (fmod 48 i (by decide))

theorem value_count (w : List (Fin 3)) (a : Fin 3) :
    (w.map Fin.val).count a.val = w.count a := by
  induction w with
  | nil => rfl
  | cons c cs ih =>
    by_cases h : c=a
    · subst c; simp [ih]
    · have ne : c.val≠a.val := fun eqn => h (Fin.ext eqn)
      simp [ih,h,ne]

theorem lift_seed (m j : Nat) (hm : 0<m) (s : String) (a b c : Nat)
    (p : Fin (m*48) → Physical (2*m)) (hi : ∀ i k,p i=p k → i=k)
    (hs : ∀ x, ∃ k,p k=x)
    (he : ∀ (i : Fin (m*48)) (h : i.val+1<m*48),
      physicalStep (2*m) j (by omega) false (p i) (letter48 s (fmod 48 i.val (by decide))) =
        p ⟨i.val+1,h⟩)
    (hp : profile ((openWord m s).map Fin.val)=[a,b,c]) :
    SeedProfile m j hm (openWord m s) a b c := by
  let w := openWord m s
  have hw : w.length=m*48-1 := by simp [w,openWord]
  have hlen : w.length+1=m*48 := by omega
  refine ⟨⟨p ⟨0,by omega⟩,indexed_seed_replay (by omega) _ w hlen p hi hs ?_⟩,?_⟩
  · intro i h
    have bound : i+1<m*48 := by omega
    simpa only [w,openWord,List.getElem_map,List.getElem_range] using he ⟨i,by omega⟩ bound
  · simp only [profile,List.cons.injEq,and_true] at hp
    exact ⟨(value_count w 0).symm.trans hp.1,(value_count w 1).symm.trans hp.2.1,
      (value_count w 2).symm.trans hp.2.2⟩

theorem simultaneous_CE_seeds (m j : Nat) (hm : 0<m) (heven : j%2=0)
    (hc : Nat.Coprime m 3) (he : Nat.Coprime m (3+8*j)) :
    SeedProfile m j hm (openWord m C) (22*m) (18*m) (8*m-1) ∧
    SeedProfile m j hm (openWord m E) (14*m) (18*m-1) (16*m) := by
  constructor
  · obtain ⟨p,hi,hs,hedge,hprof⟩ := physical_C_open_path m j hm hc heven
    apply lift_seed m j hm C _ _ _ p hi hs hedge
    simpa only [openWord,List.map_map,Function.comp_def,CPathWord] using hprof
  · obtain ⟨p,hi,hs,hedge,hprof⟩ := physical_E_open_path m j hm he false rfl
    apply lift_seed m j hm E _ _ _ p hi hs hedge
    simpa only [openWord,List.map_map,Function.comp_def,EPathWord] using hprof

#print axioms simultaneous_CE_seeds

theorem four_seed_weights (m d : Nat) (hm : 0<m) (hd : 0<d) (hle : d≤2*m) :
    ∃ c e b k : Nat, 0<c ∧ 0<e ∧ 0<b ∧ 0<k ∧
      c*(22*m)+e*(14*m)+b*(18*m)+b*(18*m-d)=k ∧
      c*(18*m)+e*(18*m-1)+b*(12*m+d-1)+b*(12*m+d-1)=k ∧
      c*(8*m-1)+e*(16*m)+b*(18*m-d)+b*(18*m)=k := by
  let Cw : Int := (12*(m:Int)-3*d+2)*(2*m)
  let Ew : Int := (12*(m:Int)-3*d+2)*(14*m+1)
  let Bw : Int := 48*(m:Int)*m-10*m-1
  have ⟨hc,he,hb,h01,h12⟩ := component_CEB_profile_mix m d (by omega) (by omega) (by omega)
  change 0<Cw at hc
  change 0<Ew at he
  change 0<Bw at hb
  change Cw*_+Ew*_+Bw*_+Bw*_ = Cw*_+Ew*_+2*Bw*_ at h01
  change Cw*_+Ew*_+2*Bw*_ = Cw*_+Ew*_+Bw*_+Bw*_ at h12
  let K := Cw.toNat*(22*m)+Ew.toNat*(14*m)+Bw.toNat*(18*m)+Bw.toNat*(18*m-d)
  have pos : 0<Cw.toNat*(22*m) := Nat.mul_pos (by omega) (by omega)
  refine ⟨Cw.toNat,Ew.toNat,Bw.toNat,K,by omega,by omega,by omega,by dsimp [K]; omega,rfl,?_,?_⟩
  all_goals
    apply Int.ofNat_inj.mp
    simp only [K,Int.natCast_add,Int.natCast_mul,Int.natCast_sub (show d≤18*m by omega),
      Int.natCast_sub (show 1≤18*m by omega),Int.natCast_sub (show 1≤12*m+d by omega),
      Int.natCast_sub (show 1≤8*m by omega),Int.natCast_add,Int.natCast_mul,
      Int.toNat_of_nonneg (Int.le_of_lt hc),Int.toNat_of_nonneg (Int.le_of_lt he),
      Int.toNat_of_nonneg (Int.le_of_lt hb),Int.natCast_one]
    grind

#print axioms four_seed_weights

def UniformFamily (m j : Nat) (hm : 0<m) : Prop :=
  let f := physicalStep (2*m) j (by omega) false
  ∃ (family : List (Nat × List (Fin 3))) (k : Nat), 0<k ∧ family≠[] ∧
    (∀ z ∈ family, 0<z.1) ∧
    (∀ z ∈ family, ∀ s, (z.2.scanl f s).Nodup ∧ ∀ x, x ∈ z.2.scanl f s) ∧
    ∀ x a, (family.map (fun z => z.1*(physicalStarts m).countP (fun s =>
      containsEdge x (f x a) (z.2.scanl f s)))).sum=k

theorem uniform_family_of_B_pair (m j d : Nat) (hm : 0<m) (hd : 0<d) (hle : d≤2*m)
    (heven : j%2=0) (hc : Nat.Coprime m 3) (he : Nat.Coprime m (3+8*j))
    (low mirror : List (Fin 3))
    (hB : SeedProfile m j hm low (18*m) (12*m+d-1) (18*m-d))
    (hM : SeedProfile m j hm mirror (18*m-d) (12*m+d-1) (18*m)) :
    UniformFamily m j hm := by
  obtain ⟨hC,hE⟩ := simultaneous_CE_seeds m j hm heven hc he
  obtain ⟨c,e,b,k,pc,pe,pb,pk,eq0,eq1,eq2⟩ := four_seed_weights m d hm hd hle
  let fam : List (Nat × List (Fin 3)) := [(c,openWord m C),(e,openWord m E),(b,low),(b,mirror)]
  have bal (a : Fin 3) : (fam.map (fun z => z.1*z.2.count a)).sum=k := by
    rcases (show a=0 ∨ a=1 ∨ a=2 by
      have := a.isLt
      rcases (show a.val=0 ∨ a.val=1 ∨ a.val=2 by omega) with h|h|h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))) with rfl|rfl|rfl
    all_goals
      simp only [fam,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
        hC.2.1,hC.2.2.1,hC.2.2.2,hE.2.1,hE.2.2.1,hE.2.2.2,
        hB.2.1,hB.2.2.1,hB.2.2.2,hM.2.1,hM.2.2.1,hM.2.2.2]
      omega
  have proof := split_hamilton_family_incidence m j hm fam k bal (by
    intro z hz
    simp only [fam,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact hC.1
    · exact hE.1
    · exact hB.1
    · exact hM.1)
  refine ⟨fam,2*k,by omega,by simp [fam],?_,proof.1,proof.2⟩
  intro z hz
  simp only [fam,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact pc
  · exact pe
  · exact pb
  · exact pb

#print axioms uniform_family_of_B_pair
end GillibertFairTraversal.PairedPrimitive
