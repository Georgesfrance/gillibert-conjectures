import FairPairedQuaternionOpenPath
import FairPairedQuaternionTranslations
import FairPairedPrimitiveSeeds

namespace GillibertFairTraversal.QuaternionPrimitive
open PairedPrimeRouting PairedPhysicalLift CyclicLift MatchingWord

abbrev openWord := PairedPrimitive.openWord

def SeedProfile (m j : Nat) (hm : 0<m) (w : List (Fin 3)) (a b c : Nat) : Prop :=
  let f := physicalStep (2*m) j (by omega) true
  (∃ s,(w.scanl f s).Nodup ∧ ∀ x,x ∈ w.scanl f s) ∧
    w.count 0=a ∧ w.count 1=b ∧ w.count 2=c

def UniformFamily (m j : Nat) (hm : 0<m) : Prop :=
  let f := physicalStep (2*m) j (by omega) true
  ∃ (family : List (Nat × List (Fin 3))) (k : Nat),0<k ∧ family≠[] ∧
    (∀ z ∈ family,0<z.1) ∧
    (∀ z ∈ family,∀ s,(z.2.scanl f s).Nodup ∧ ∀ x,x ∈ z.2.scanl f s) ∧
    ∀ x a,(family.map (fun z => z.1*(physicalStarts m).countP (fun s =>
      containsEdge x (f x a) (z.2.scanl f s)))).sum=k

theorem lift_seed (m j : Nat) (hm : 0<m) (s : String) (a b c : Nat)
    (p : Fin (m*48) → Physical (2*m)) (hi : ∀ i k,p i=p k → i=k)
    (hs : ∀ x,∃ k,p k=x)
    (he : ∀ (i : Fin (m*48)) (h : i.val+1<m*48),
      physicalStep (2*m) j (by omega) true (p i) (letter48 s (fmod 48 i.val (by decide)))=
        p ⟨i.val+1,h⟩)
    (hp : profile ((openWord m s).map Fin.val)=[a,b,c]) :
    SeedProfile m j hm (openWord m s) a b c := by
  let w := openWord m s
  have hw : w.length=m*48-1 := by simp [w,PairedPrimitive.openWord]
  have hlen : w.length+1=m*48 := by omega
  refine ⟨⟨p ⟨0,by omega⟩,indexed_seed_replay (by omega) _ w hlen p hi hs ?_⟩,?_⟩
  · intro i h
    have bound : i+1<m*48 := by omega
    simpa only [w,openWord,PairedPrimitive.openWord,List.getElem_map,List.getElem_range] using he ⟨i,by omega⟩ bound
  · simp only [profile,List.cons.injEq,and_true] at hp
    exact ⟨(PairedPrimitive.value_count w 0).symm.trans hp.1,
      (PairedPrimitive.value_count w 1).symm.trans hp.2.1,
      (PairedPrimitive.value_count w 2).symm.trans hp.2.2⟩

def RowWord (m : Nat) (s : String) :=
  (List.range (m*48)).map fun k => (letter48 s (fmod 48 k (by decide))).val

theorem row_profile (s : String) (a b c : Nat)
    (hbase : profile (RowWord 1 s)=[a,b,c]) (m : Nat) :
    profile (RowWord m s)=[m*a,m*b,m*c] := by
  have next (n : Nat) : RowWord (n+1) s=RowWord n s++RowWord 1 s := by
    unfold RowWord
    rw [Nat.succ_mul,List.range_add,List.map_append,List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    apply congrArg (fun i => (letter48 s i).val)
    apply Fin.ext
    change (n*48+k)%48=k%48
    simp
  induction m with
  | zero => simp [RowWord,profile]
  | succ n ih =>
    rw [next]
    simp only [profile,List.cons.injEq,List.count_append,Nat.succ_mul,and_true] at ih hbase ⊢
    exact ⟨by omega,by omega,by omega⟩

theorem open_profile (s : String) (a b c : Nat) (m : Nat) (hm : 0<m)
    (hbase : profile (RowWord 1 s)=[a,b,c])
    (hlast : (letter48 s (47 : Fin 48)).val=1) :
    profile ((openWord m s).map Fin.val)=[a*m,b*m-1,c*m] := by
  have wrap : fmod 48 (m*48-1) (by decide)=(47 : Fin 48) := Fin.ext (by
    change (m*48-1)%48=47
    omega)
  have split : RowWord m s=(openWord m s).map Fin.val++[1] := by
    unfold RowWord openWord PairedPrimitive.openWord
    conv => lhs; rw [show m*48=(m*48-1)+1 by omega,List.range_succ,List.map_append]
    simp only [List.map_cons,List.map_nil,wrap,hlast,List.map_map,Function.comp_def]
  have h := row_profile s a b c hbase m
  rw [split] at h
  simp only [profile,List.count_append,List.cons.injEq,and_true] at h ⊢
  simp at h
  grind

private theorem scan_transport {V C : Type} (F : V → V) (f : V → C → V)
    (hc : ∀ v c,F (f v c)=f (F v) c) (s : V) (w : List C) :
    (w.scanl f s).map F=w.scanl f (F s) := by
  induction w generalizing s with
  | nil => rfl
  | cons c cs ih => simp only [List.scanl_cons,List.map_cons,ih,hc]

theorem quaternion_hamilton_replay (m j : Nat) (hm : 0<m) (w : List (Fin 3))
    (s : Physical (2*m)) :
    let f := physicalStep (2*m) j (by omega) true
    (w.scanl f s).Nodup → (∀ v,v ∈ w.scanl f s) → ∀ t,
      (w.scanl f t).Nodup ∧ ∀ v,v ∈ w.scanl f t := by
  intro f hn hall t
  obtain ⟨F,h0,hi,hs,hc⟩ := QuaternionTranslation.quaternion_colour_transitive m j hm s t
  have ht := scan_transport F f hc s w
  rw [h0] at ht
  rw [←ht]
  refine ⟨hn.map F (fun _ _ h eqn => h (hi _ _ eqn)),?_⟩
  intro v
  obtain ⟨u,hu⟩ := hs v
  exact List.mem_map.mpr ⟨u,hall u,hu⟩

private theorem count_pred {A : Type} (l : List A) (p : A → Bool) :
    (l.map (fun z => if p z then 1 else 0)).sum=l.countP p := by
  induction l with
  | nil => rfl
  | cons z zs ih => cases h : p z <;> simp [ih,h,Nat.add_comm]

theorem quaternion_family_incidence (m j : Nat) (hm : 0<m)
    (family : List (Nat × List (Fin 3))) (k : Nat)
    (balanced : ∀ a : Fin 3,(family.map (fun z => z.1*z.2.count a)).sum=k) :
    let f := physicalStep (2*m) j (by omega) true
    (∀ z ∈ family,∃ s,(z.2.scanl f s).Nodup ∧ ∀ v,v ∈ z.2.scanl f s) →
    (∀ z ∈ family,∀ s,(z.2.scanl f s).Nodup ∧ ∀ v,v ∈ z.2.scanl f s) ∧
    ∀ x a,(family.map (fun z => z.1*(physicalStarts m).countP (fun s =>
      containsEdge x (f x a) (z.2.scanl f s)))).sum=2*k := by
  intro f seed
  have allH z (hz : z ∈ family) : ∀ s,(z.2.scanl f s).Nodup ∧ ∀ v,v ∈ z.2.scanl f s := by
    obtain ⟨s,hn,hs⟩ := seed z hz
    exact quaternion_hamilton_replay m j hm z.2 s hn hs
  refine ⟨allH,?_⟩
  intro x a
  have counted : (family.map (fun z => z.1*((physicalStarts m).map (hits f x (f x a) z.2)).sum)).sum=2*k := by
    have eqn : ∀ zs : List (Nat × List (Fin 3)),
        (zs.map (fun z => z.1*((physicalStarts m).map (hits f x (f x a) z.2)).sum)).sum=
          2*(zs.map (fun z => z.1*z.2.count a)).sum := by
      intro zs
      induction zs with
      | nil => simp
      | cons z zs ih =>
        simp only [List.map_cons,List.sum_cons,ih]
        have hcount : ((physicalStarts m).map (hits f x (f x a) z.2)).sum=2*z.2.count a :=
          physical_model_edge_count m j hm true x a z.2
        rw [hcount]
        grind
    rw [eqn,balanced]
  rw [←counted]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z hz
  apply congrArg (z.1*·)
  rw [←count_pred]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  exact (hits_indicator f x (f x a) z.2 s (allH z hz s).1).symm

theorem uniform_family_of_two_seeds (m j : Nat) (hm : 0<m)
    (u v : List (Fin 3)) (a b c e f g : Nat)
    (hu : SeedProfile m j hm u a b c) (hv : SeedProfile m j hm v e f g)
    (U V K : Nat) (hU : 0<U) (hV : 0<V) (hK : 0<K)
    (h0 : U*a+V*e=K) (h1 : U*b+V*f=K) (h2 : U*c+V*g=K) :
    UniformFamily m j hm := by
  let fam := [(U,u),(V,v)]
  have bal (r : Fin 3) : (fam.map (fun z => z.1*z.2.count r)).sum=K := by
    have cases3 : r=0 ∨ r=1 ∨ r=2 := by
      rcases (show r.val=0 ∨ r.val=1 ∨ r.val=2 by omega) with h|h|h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    rcases cases3 with rfl|rfl|rfl
    all_goals simp only [fam,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
      hu.2.1,hu.2.2.1,hu.2.2.2,hv.2.1,hv.2.2.1,hv.2.2.2]
    · exact h0
    · exact h1
    · exact h2
  have full := quaternion_family_incidence m j hm fam K bal (by
    intro z hz
    simp only [fam,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    · exact hu.1
    · exact hv.1)
  refine ⟨fam,2*K,by omega,by simp [fam],?_,full.1,full.2⟩
  intro z hz
  simp only [fam,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl
  · exact hU
  · exact hV

#print axioms lift_seed
#print axioms row_profile
#print axioms open_profile
#print axioms quaternion_hamilton_replay
#print axioms quaternion_family_incidence
#print axioms uniform_family_of_two_seeds
end GillibertFairTraversal.QuaternionPrimitive
