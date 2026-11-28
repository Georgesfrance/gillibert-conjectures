import FairEvenGPActions
import AutEdgeAction

namespace GillibertFairTraversal.EvenGP
open SimpleGraph
noncomputable section

def spokeEdge (m k : ℕ) [NeZero (2*m)] (i : ZMod (2*m)) : (graph m k).edgeSet :=
  ⟨s((false,i),(true,i)),spoke_adj m k i⟩

def outerEdge (m k : ℕ) [NeZero (2*m)] (hm : 2 ≤ m) (i : ZMod (2*m)) :
    (graph m k).edgeSet := ⟨s((false,i),(false,i+1)),outer_adj m k hm i⟩

def innerEdge (m k : ℕ) [NeZero (2*m)] (hk : (k : ZMod (2*m)) ≠ 0) (i : ZMod (2*m)) :
    (graph m k).edgeSet := ⟨s((true,i),(true,i+(k : ZMod (2*m)))),inner_adj m k hk i⟩

def spokes (m k : ℕ) [NeZero (2*m)] : Finset (graph m k).edgeSet :=
  Finset.univ.image (spokeEdge m k)

theorem spokeEdge_injective (m k : ℕ) [NeZero (2*m)] : Function.Injective (spokeEdge m k) := by
  intro i j hij
  have h := congrArg (fun e : (graph m k).edgeSet => e.val.map Prod.snd) hij
  change s(i,i)=s(j,j) at h
  rcases Sym2.eq_iff.mp h with h | h <;> exact h.1

theorem spokes_card (m k : ℕ) [NeZero (2*m)] : (spokes m k).card=2*m := by
  rw [spokes,Finset.card_image_of_injective _ (spokeEdge_injective m k)]
  simp only [Finset.card_univ,ZMod.card]

theorem edge_classification (m k : ℕ) [NeZero (2*m)] (hm : 2 ≤ m)
    (hk : (k : ZMod (2*m)) ≠ 0) (e : (graph m k).edgeSet) :
    (∃ i,e=spokeEdge m k i) ∨ (∃ i,e=outerEdge m k hm i) ∨
      (∃ i,e=innerEdge m k hk i) := by
  rcases e with ⟨e,he⟩
  induction e using Sym2.ind with
  | _ x y =>
    rcases x with ⟨b,x⟩
    rcases y with ⟨c,y⟩
    rcases he.2 with ⟨hbc,hout | hin⟩ | ⟨hbc,hxy⟩
    · obtain ⟨rfl,hout⟩ := hout
      have hc : c=false := hbc.symm
      subst c
      rcases hout with h | h
      · change y=x+1 at h; subst y; exact Or.inr (Or.inl ⟨x,rfl⟩)
      · change x=y+1 at h; subst x
        exact Or.inr (Or.inl ⟨y,Subtype.ext Sym2.eq_swap⟩)
    · obtain ⟨rfl,hin⟩ := hin
      have hc : c=true := hbc.symm
      subst c
      rcases hin with h | h
      · change y=x+(k : ZMod (2*m)) at h; subst y; exact Or.inr (Or.inr ⟨x,rfl⟩)
      · change x=y+(k : ZMod (2*m)) at h; subst x
        exact Or.inr (Or.inr ⟨y,Subtype.ext Sym2.eq_swap⟩)
    · change x=y at hxy
      subst y
      cases b <;> cases c
      · exact (hbc rfl).elim
      · exact Or.inl ⟨x,rfl⟩
      · exact Or.inl ⟨x,Subtype.ext Sym2.eq_swap⟩
      · exact (hbc rfl).elim

theorem mk_mem_spokes_iff (m k : ℕ) [NeZero (2*m)] (x y : Bool × ZMod (2*m))
    (hxy : (graph m k).Adj x y) :
    (⟨s(x,y),hxy⟩ : (graph m k).edgeSet) ∈ spokes m k ↔ x.1≠y.1 := by
  constructor
  · intro he
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp he
    have hh := congrArg Subtype.val hi
    change s((false,i),(true,i))=s(x,y) at hh
    rcases Sym2.eq_iff.mp hh with h | h
    · have hx := congrArg Prod.fst h.1
      have hy := congrArg Prod.fst h.2
      simpa only [← hx,← hy] using (Bool.false_ne_true)
    · have hx := congrArg Prod.fst h.2
      have hy := congrArg Prod.fst h.1
      simpa only [← hx,← hy] using (by decide : true ≠ false)
  · intro hbc
    have hc : x.2=y.2 := by
      rcases hxy.2 with h | h
      · exact (hbc h.1).elim
      · exact h.2
    rcases x with ⟨b,x⟩
    rcases y with ⟨c,y⟩
    change x=y at hc
    subst y
    cases b <;> cases c
    · exact (hbc rfl).elim
    · exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩
    · exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,Subtype.ext Sym2.eq_swap⟩
    · exact (hbc rfl).elim

theorem spokes_stable (m k : ℕ) [NeZero (2*m)] (φ : layerAut m k) (e : (graph m k).edgeSet) :
    (φ.val.mapEdgeSet e) ∈ spokes m k ↔ e ∈ spokes m k := by
  rcases e with ⟨e,he⟩
  induction e using Sym2.ind with
  | _ x y =>
    change (graph m k).Adj x y at he
    have hmap : φ.val.mapEdgeSet ⟨s(x,y),he⟩=
        ⟨s(φ.val x,φ.val y),φ.val.toHom.map_adj he⟩ := Subtype.ext rfl
    rw [hmap]
    rw [mk_mem_spokes_iff,mk_mem_spokes_iff]
    exact not_congr (φ.property x y)

theorem shift_spokeEdge (m k : ℕ) [NeZero (2*m)] (t i : ZMod (2*m)) :
    (shift m k t).mapEdgeSet (spokeEdge m k i)=spokeEdge m k (i+t) := by
  apply Subtype.ext
  rfl

theorem shift_outerEdge (m k : ℕ) [NeZero (2*m)] (hm : 2 ≤ m) (t i : ZMod (2*m)) :
    (shift m k t).mapEdgeSet (outerEdge m k hm i)=outerEdge m k hm (i+t) := by
  apply Subtype.ext
  change s((false,i+t),(false,(i+1)+t))=s((false,i+t),(false,(i+t)+1))
  rw [show (i+1)+t=(i+t)+1 by abel]

theorem shift_innerEdge (m k : ℕ) [NeZero (2*m)] (hk : (k : ZMod (2*m)) ≠ 0)
    (t i : ZMod (2*m)) :
    (shift m k t).mapEdgeSet (innerEdge m k hk i)=innerEdge m k hk (i+t) := by
  apply Subtype.ext
  change s((true,i+t),(true,(i+↑k)+t))=s((true,i+t),(true,(i+t)+↑k))
  rw [show (i+(k : ZMod (2*m)))+t=(i+t)+↑k by abel]

theorem swapScale_outer_zero (m k : ℕ) [NeZero (2*m)] (hm : 2 ≤ m) (hsq : (k : ZMod (2*m))^2=1 ∨ (k : ZMod (2*m))^2= -1)
    (hk : (k : ZMod (2*m)) ≠ 0) :
    (swapScale m k hm hsq).mapEdgeSet (outerEdge m k hm 0)=innerEdge m k hk 0 := by
  apply Subtype.ext
  change s(swapScale m k hm hsq (false,0),swapScale m k hm hsq (false,0+1))=
    s((true,(0 : ZMod (2*m))),(true,(0 : ZMod (2*m))+(k : ZMod (2*m))))
  simp only [swapScale_apply,Bool.not_false,mul_zero,zero_add,mul_one]

theorem spokes_transitive (m k : ℕ) [NeZero (2*m)] (x y : (graph m k).edgeSet)
    (hx : x ∈ spokes m k) (hy : y ∈ spokes m k) :
    ∃ φ : layerAut m k,φ.val.mapEdgeSet x=y := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
  refine ⟨⟨shift m k (j-i),shift_mem_layerAut m k _⟩,?_⟩
  rw [shift_spokeEdge,show i+(j-i)=j by abel]

theorem raw_ring_edge_injective (m : ℕ) (c : Bool) (r : ZMod (2*m))
    (hr : r+r ≠ 0) :
    Function.Injective (fun i : ZMod (2*m) => s((c,i),(c,i+r))) := by
  intro i j hij
  rcases Sym2.eq_iff.mp hij with h | h
  · exact congrArg Prod.snd h.1
  · have h1 : i=j+r := congrArg Prod.snd h.1
    have h2 : i+r=j := congrArg Prod.snd h.2
    have hz : r+r=0 := by
      apply add_left_cancel (a := i)
      calc i+(r+r) = (i+r)+r := by abel
           _ = j+r := by rw [h2]
           _ = i := h1.symm
           _ = i+0 := (add_zero i).symm
    exact (hr hz).elim

theorem two_ne_zero (m : ℕ) (hm : 2 ≤ m) :
    (1 : ZMod (2*m))+1 ≠ 0 := by
  intro h
  have h' : (2 : ZMod (2*m))=0 := by simpa only [one_add_one_eq_two] using h
  have hv := congrArg ZMod.val h'
  simp only [ZMod.val_ofNat,ZMod.val_zero] at hv
  rw [Nat.mod_eq_of_lt (by omega)] at hv
  omega

theorem inner_double_step_ne_zero (m k : ℕ) [NeZero (2*m)] (hm : 2 ≤ m) (hsq : (k : ZMod (2*m))^2=1 ∨ (k : ZMod (2*m))^2= -1) :
    (k : ZMod (2*m))+k ≠ 0 := by
  intro h
  have hh : (k : ZMod (2*m))*((1 : ZMod (2*m))+1)=
      (k : ZMod (2*m))*0 := by simpa only [mul_add,mul_one,mul_zero] using h
  exact two_ne_zero m hm (scale_injective m k hsq hh)

theorem outerEdge_injective (m k : ℕ) [NeZero (2*m)] (hm : 2 ≤ m) :
    Function.Injective (outerEdge m k hm) := by
  intro i j h
  exact raw_ring_edge_injective m false 1 (two_ne_zero m hm) (congrArg Subtype.val h)

theorem innerEdge_injective (m k : ℕ) [NeZero (2*m)] (hm : 2 ≤ m) (hsq : (k : ZMod (2*m))^2=1 ∨ (k : ZMod (2*m))^2= -1)
    (hk : (k : ZMod (2*m)) ≠ 0) : Function.Injective (innerEdge m k hk) := by
  intro i j h
  exact raw_ring_edge_injective m true k (inner_double_step_ne_zero m k hm hsq)
    (congrArg Subtype.val h)

theorem outerEdge_not_spoke (m k : ℕ) [NeZero (2*m)] (hm : 2 ≤ m) (i : ZMod (2*m)) :
    outerEdge m k hm i ∉ spokes m k := by
  rw [outerEdge,mk_mem_spokes_iff]
  simp

theorem innerEdge_not_spoke (m k : ℕ) [NeZero (2*m)] (hk : (k : ZMod (2*m)) ≠ 0)
    (i : ZMod (2*m)) : innerEdge m k hk i ∉ spokes m k := by
  rw [innerEdge,mk_mem_spokes_iff]
  simp

theorem cycle_classes_union (m k : ℕ) [NeZero (2*m)] (hm : 2 ≤ m)
    (hk : (k : ZMod (2*m)) ≠ 0) :
    (spokes m k)ᶜ=Finset.univ.image (outerEdge m k hm) ∪
      Finset.univ.image (innerEdge m k hk) := by
  ext e
  simp only [Finset.mem_compl,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · intro he
    rcases edge_classification m k hm hk e with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact (he (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)).elim
    · exact Or.inl ⟨i,rfl⟩
    · exact Or.inr ⟨i,rfl⟩
  · rintro (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact outerEdge_not_spoke m k hm i
    · exact innerEdge_not_spoke m k hk i

theorem cycle_classes_disjoint (m k : ℕ) [NeZero (2*m)] (hm : 2 ≤ m)
    (hk : (k : ZMod (2*m)) ≠ 0) :
    Disjoint (Finset.univ.image (outerEdge m k hm))
      (Finset.univ.image (innerEdge m k hk)) := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hf
  have hh := congrArg (fun e : (graph m k).edgeSet => e.val.map Prod.fst) hj
  change s(true,true)=s(false,false) at hh
  rcases Sym2.eq_iff.mp hh with h | h <;> exact Bool.noConfusion h.1

theorem cycles_card (m k : ℕ) [NeZero (2*m)] (hm : 2 ≤ m) (hsq : (k : ZMod (2*m))^2=1 ∨ (k : ZMod (2*m))^2= -1)
    (hk : (k : ZMod (2*m)) ≠ 0) : (spokes m k)ᶜ.card=4*m := by
  rw [cycle_classes_union m k hm hk,Finset.card_union_of_disjoint
    (cycle_classes_disjoint m k hm hk),
    Finset.card_image_of_injective _ (outerEdge_injective m k hm),
    Finset.card_image_of_injective _ (innerEdge_injective m k hm hsq hk)]
  simp only [Finset.card_univ,ZMod.card]
  omega

theorem cycle_edge_reachable_from_outer_zero (m k : ℕ) [NeZero (2*m)] (hm : 2 ≤ m) (hsq : (k : ZMod (2*m))^2=1 ∨ (k : ZMod (2*m))^2= -1)
    (hk : (k : ZMod (2*m)) ≠ 0) (e : (graph m k).edgeSet)
    (he : e ∈ (spokes m k)ᶜ) :
    ∃ φ : layerAut m k,φ.val.mapEdgeSet (outerEdge m k hm 0)=e := by
  rcases edge_classification m k hm hk e with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
  · exact (Finset.mem_compl.mp he
      (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)).elim
  · refine ⟨⟨shift m k i,shift_mem_layerAut m k i⟩,?_⟩
    simpa only [zero_add] using shift_outerEdge m k hm i 0
  · let φ : layerAut m k := ⟨shift m k i,shift_mem_layerAut m k i⟩
    let ψ : layerAut m k := ⟨swapScale m k hm hsq,swapScale_mem_layerAut m k hm hsq⟩
    refine ⟨φ*ψ,?_⟩
    apply Subtype.ext
    change s(shift m k i (swapScale m k hm hsq (false,0)),
      shift m k i (swapScale m k hm hsq (false,0+1)))=
      s((true,i),(true,i+↑k))
    simp only [swapScale_apply,shift_apply,Bool.not_false,mul_zero,zero_add,mul_one]
    rw [add_comm (k : ZMod (2*m)) i]

@[instance_reducible] def layerEdgeAction (m k : ℕ) [NeZero (2*m)] : MulAction (layerAut m k) (graph m k).edgeSet :=
  autEdgeAction (graph m k) (layerAut m k).subtype

theorem cycles_transitive (m k : ℕ) [NeZero (2*m)] (hm : 2 ≤ m) (hsq : (k : ZMod (2*m))^2=1 ∨ (k : ZMod (2*m))^2= -1)
    (hk : (k : ZMod (2*m)) ≠ 0) (x y : (graph m k).edgeSet)
    (hx : x ∈ (spokes m k)ᶜ) (hy : y ∈ (spokes m k)ᶜ) :
    ∃ φ : layerAut m k,φ.val.mapEdgeSet x=y := by
  let _ := layerEdgeAction m k
  obtain ⟨φ,hφ⟩ := cycle_edge_reachable_from_outer_zero m k hm hsq hk x hx
  obtain ⟨ψ,hψ⟩ := cycle_edge_reachable_from_outer_zero m k hm hsq hk y hy
  change φ • outerEdge m k hm 0=x at hφ
  change ψ • outerEdge m k hm 0=y at hψ
  refine ⟨ψ*φ⁻¹,?_⟩
  change (ψ*φ⁻¹) • x=y
  rw [mul_smul,← hφ,inv_smul_smul,hψ]

#print axioms spokes_card
#print axioms spokes_stable
#print axioms spokes_transitive
#print axioms cycles_card
#print axioms cycles_transitive
end
end GillibertFairTraversal.EvenGP
