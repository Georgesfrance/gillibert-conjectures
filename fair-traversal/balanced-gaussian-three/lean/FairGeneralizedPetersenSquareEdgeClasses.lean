import FairGeneralizedPetersenSquareActions
import AutEdgeAction

/-! SOURCE ONLY, NOT CHECKED. Actual edge classes for generic GP(n,k),
with no parity restriction. Adapted from the frozen even-GP proofs;
the step-based adjacency classification below is rewritten explicitly.
Its imported generic action module is also currently unverified. -/
namespace GillibertFairTraversal.GeneralizedPetersen.SquareActions
open SimpleGraph
noncomputable section

def spokeEdge (n k : ℕ) [NeZero (n)] (i : ZMod (n)) : (graph n k).edgeSet :=
  ⟨s((false,i),(true,i)),spoke_adj n k i⟩

def outerEdge (n k : ℕ) [NeZero (n)] (hn : 3 ≤ n) (i : ZMod (n)) :
    (graph n k).edgeSet := ⟨s((false,i),(false,i+1)),outer_adj n k hn i⟩

def innerEdge (n k : ℕ) [NeZero (n)] (hk : (k : ZMod (n)) ≠ 0) (i : ZMod (n)) :
    (graph n k).edgeSet := ⟨s((true,i),(true,i+(k : ZMod (n)))),inner_adj n k hk i⟩

def spokes (n k : ℕ) [NeZero (n)] : Finset (graph n k).edgeSet :=
  Finset.univ.image (spokeEdge n k)

theorem spokeEdge_injective (n k : ℕ) [NeZero (n)] : Function.Injective (spokeEdge n k) := by
  intro i j hij
  have h := congrArg (fun e : (graph n k).edgeSet => e.val.map Prod.snd) hij
  change s(i,i)=s(j,j) at h
  rcases Sym2.eq_iff.mp h with h | h <;> exact h.1

theorem spokes_card (n k : ℕ) [NeZero (n)] : (spokes n k).card=n := by
  rw [spokes,Finset.card_image_of_injective _ (spokeEdge_injective n k)]
  simp only [Finset.card_univ,ZMod.card]

theorem edge_classification (n k : ℕ) [NeZero (n)] (hn : 3 ≤ n)
    (hk : (k : ZMod (n)) ≠ 0) (e : (graph n k).edgeSet) :
    (∃ i,e=spokeEdge n k i) ∨ (∃ i,e=outerEdge n k hn i) ∨
      (∃ i,e=innerEdge n k hk i) := by
  rcases e with ⟨e,he⟩
  induction e using Sym2.ind with
  | _ x y =>
    rcases x with ⟨b,x⟩
    rcases y with ⟨c,y⟩
    rcases he.2 with ⟨hbc,hstep⟩ | ⟨hbc,hxy⟩
    · have hc : b=c := hbc
      subst c
      cases b
      · rcases hstep with h | h
        · change y=x+1 at h
          subst y
          exact Or.inr (Or.inl ⟨x,rfl⟩)
        · change x=y+1 at h
          subst x
          exact Or.inr (Or.inl ⟨y,Subtype.ext Sym2.eq_swap⟩)
      · rcases hstep with h | h
        · change y=x+(k : ZMod n) at h
          subst y
          exact Or.inr (Or.inr ⟨x,rfl⟩)
        · change x=y+(k : ZMod n) at h
          subst x
          exact Or.inr (Or.inr ⟨y,Subtype.ext Sym2.eq_swap⟩)
    · change x=y at hxy
      subst y
      cases b <;> cases c
      · exact (hbc rfl).elim
      · exact Or.inl ⟨x,rfl⟩
      · exact Or.inl ⟨x,Subtype.ext Sym2.eq_swap⟩
      · exact (hbc rfl).elim

theorem mk_mem_spokes_iff (n k : ℕ) [NeZero (n)] (x y : Bool × ZMod (n))
    (hxy : (graph n k).Adj x y) :
    (⟨s(x,y),hxy⟩ : (graph n k).edgeSet) ∈ spokes n k ↔ x.1≠y.1 := by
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

theorem spokes_stable (n k : ℕ) [NeZero (n)] (φ : layerAut n k) (e : (graph n k).edgeSet) :
    (φ.val.mapEdgeSet e) ∈ spokes n k ↔ e ∈ spokes n k := by
  rcases e with ⟨e,he⟩
  induction e using Sym2.ind with
  | _ x y =>
    change (graph n k).Adj x y at he
    have hmap : φ.val.mapEdgeSet ⟨s(x,y),he⟩=
        ⟨s(φ.val x,φ.val y),φ.val.toHom.map_adj he⟩ := Subtype.ext rfl
    rw [hmap]
    rw [mk_mem_spokes_iff,mk_mem_spokes_iff]
    exact not_congr (φ.property x y)

theorem cycles_stable (n k : ℕ) [NeZero n] (φ : layerAut n k) (e : (graph n k).edgeSet) :
    φ.val.mapEdgeSet e ∈ (spokes n k)ᶜ ↔ e ∈ (spokes n k)ᶜ := by
  simpa only [Finset.mem_compl] using not_congr (spokes_stable n k φ e)

theorem spokes_eq_filter (n k : ℕ) [NeZero n] :
    spokes n k=Finset.univ.filter
      (fun e : (graph n k).edgeSet => e.val.map Prod.fst=s(false,true)) := by
  ext e
  rcases e with ⟨e,he⟩
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    change (⟨s(x,y),he⟩ : (graph n k).edgeSet)∈spokes n k ↔
      s(x.1,y.1)=s(false,true)
    have hxy : (graph n k).Adj x y := (graph n k).mem_edgeSet.mp he
    change (⟨s(x,y),hxy⟩ : (graph n k).edgeSet) ∈ spokes n k ↔ _
    rw [mk_mem_spokes_iff n k x y hxy]
    cases hx : x.1 <;> cases hy : y.1 <;> simp [hx,hy,Sym2.eq_iff]

theorem shift_spokeEdge (n k : ℕ) [NeZero (n)] (t i : ZMod (n)) :
    (shift n k t).mapEdgeSet (spokeEdge n k i)=spokeEdge n k (i+t) := by
  apply Subtype.ext
  rfl

theorem shift_outerEdge (n k : ℕ) [NeZero (n)] (hn : 3 ≤ n) (t i : ZMod (n)) :
    (shift n k t).mapEdgeSet (outerEdge n k hn i)=outerEdge n k hn (i+t) := by
  apply Subtype.ext
  change s((false,i+t),(false,(i+1)+t))=s((false,i+t),(false,(i+t)+1))
  rw [show (i+1)+t=(i+t)+1 by abel]

theorem shift_innerEdge (n k : ℕ) [NeZero (n)] (hk : (k : ZMod (n)) ≠ 0)
    (t i : ZMod (n)) :
    (shift n k t).mapEdgeSet (innerEdge n k hk i)=innerEdge n k hk (i+t) := by
  apply Subtype.ext
  change s((true,i+t),(true,(i+↑k)+t))=s((true,i+t),(true,(i+t)+↑k))
  rw [show (i+(k : ZMod (n)))+t=(i+t)+↑k by abel]

theorem swapScale_outer_zero (n k : ℕ) [NeZero (n)] (hn : 3 ≤ n) (hsq : (k : ZMod (n))^2=1 ∨ (k : ZMod (n))^2= -1)
    (hk : (k : ZMod (n)) ≠ 0) :
    (swapScale n k hn hsq).mapEdgeSet (outerEdge n k hn 0)=innerEdge n k hk 0 := by
  apply Subtype.ext
  change s(swapScale n k hn hsq (false,0),swapScale n k hn hsq (false,0+1))=
    s((true,(0 : ZMod (n))),(true,(0 : ZMod (n))+(k : ZMod (n))))
  simp only [swapScale_apply,Bool.not_false,mul_zero,zero_add,mul_one]

theorem spokes_transitive (n k : ℕ) [NeZero (n)] (x y : (graph n k).edgeSet)
    (hx : x ∈ spokes n k) (hy : y ∈ spokes n k) :
    ∃ φ : layerAut n k,φ.val.mapEdgeSet x=y := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
  refine ⟨⟨shift n k (j-i),shift_mem_layerAut n k _⟩,?_⟩
  rw [shift_spokeEdge,show i+(j-i)=j by abel]

theorem raw_ring_edge_injective (n : ℕ) (c : Bool) (r : ZMod (n))
    (hr : r+r ≠ 0) :
    Function.Injective (fun i : ZMod (n) => s((c,i),(c,i+r))) := by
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

theorem two_ne_zero (n : ℕ) (hn : 3 ≤ n) :
    (1 : ZMod (n))+1 ≠ 0 := by
  intro h
  have h' : (2 : ZMod (n))=0 := by simpa only [one_add_one_eq_two] using h
  have hv := congrArg ZMod.val h'
  simp only [ZMod.val_ofNat,ZMod.val_zero] at hv
  rw [Nat.mod_eq_of_lt (by omega)] at hv
  omega

theorem inner_double_step_ne_zero (n k : ℕ) [NeZero (n)] (hn : 3 ≤ n) (hsq : (k : ZMod (n))^2=1 ∨ (k : ZMod (n))^2= -1) :
    (k : ZMod (n))+k ≠ 0 := by
  intro h
  have hh : (k : ZMod (n))*((1 : ZMod (n))+1)=
      (k : ZMod (n))*0 := by simpa only [mul_add,mul_one,mul_zero] using h
  exact two_ne_zero n hn (scale_injective n k hsq hh)

theorem outerEdge_injective (n k : ℕ) [NeZero (n)] (hn : 3 ≤ n) :
    Function.Injective (outerEdge n k hn) := by
  intro i j h
  exact raw_ring_edge_injective n false 1 (two_ne_zero n hn) (congrArg Subtype.val h)

theorem innerEdge_injective (n k : ℕ) [NeZero (n)] (hn : 3 ≤ n) (hsq : (k : ZMod (n))^2=1 ∨ (k : ZMod (n))^2= -1)
    (hk : (k : ZMod (n)) ≠ 0) : Function.Injective (innerEdge n k hk) := by
  intro i j h
  exact raw_ring_edge_injective n true k (inner_double_step_ne_zero n k hn hsq)
    (congrArg Subtype.val h)

theorem outerEdge_not_spoke (n k : ℕ) [NeZero (n)] (hn : 3 ≤ n) (i : ZMod (n)) :
    outerEdge n k hn i ∉ spokes n k := by
  rw [outerEdge,mk_mem_spokes_iff]
  simp

theorem innerEdge_not_spoke (n k : ℕ) [NeZero (n)] (hk : (k : ZMod (n)) ≠ 0)
    (i : ZMod (n)) : innerEdge n k hk i ∉ spokes n k := by
  rw [innerEdge,mk_mem_spokes_iff]
  simp

theorem cycle_classes_union (n k : ℕ) [NeZero (n)] (hn : 3 ≤ n)
    (hk : (k : ZMod (n)) ≠ 0) :
    (spokes n k)ᶜ=Finset.univ.image (outerEdge n k hn) ∪
      Finset.univ.image (innerEdge n k hk) := by
  ext e
  simp only [Finset.mem_compl,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · intro he
    rcases edge_classification n k hn hk e with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact (he (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)).elim
    · exact Or.inl ⟨i,rfl⟩
    · exact Or.inr ⟨i,rfl⟩
  · rintro (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact outerEdge_not_spoke n k hn i
    · exact innerEdge_not_spoke n k hk i

theorem cycle_classes_disjoint (n k : ℕ) [NeZero (n)] (hn : 3 ≤ n)
    (hk : (k : ZMod (n)) ≠ 0) :
    Disjoint (Finset.univ.image (outerEdge n k hn))
      (Finset.univ.image (innerEdge n k hk)) := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hf
  have hh := congrArg (fun e : (graph n k).edgeSet => e.val.map Prod.fst) hj
  change s(true,true)=s(false,false) at hh
  rcases Sym2.eq_iff.mp hh with h | h <;> exact Bool.noConfusion h.1

theorem cycles_card (n k : ℕ) [NeZero (n)] (hn : 3 ≤ n) (hsq : (k : ZMod (n))^2=1 ∨ (k : ZMod (n))^2= -1)
    (hk : (k : ZMod (n)) ≠ 0) : (spokes n k)ᶜ.card=2*n := by
  rw [cycle_classes_union n k hn hk,Finset.card_union_of_disjoint
    (cycle_classes_disjoint n k hn hk),
    Finset.card_image_of_injective _ (outerEdge_injective n k hn),
    Finset.card_image_of_injective _ (innerEdge_injective n k hn hsq hk)]
  simp only [Finset.card_univ,ZMod.card]
  omega

theorem cycle_edge_reachable_from_outer_zero (n k : ℕ) [NeZero (n)] (hn : 3 ≤ n) (hsq : (k : ZMod (n))^2=1 ∨ (k : ZMod (n))^2= -1)
    (hk : (k : ZMod (n)) ≠ 0) (e : (graph n k).edgeSet)
    (he : e ∈ (spokes n k)ᶜ) :
    ∃ φ : layerAut n k,φ.val.mapEdgeSet (outerEdge n k hn 0)=e := by
  rcases edge_classification n k hn hk e with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
  · exact (Finset.mem_compl.mp he
      (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)).elim
  · refine ⟨⟨shift n k i,shift_mem_layerAut n k i⟩,?_⟩
    simpa only [zero_add] using shift_outerEdge n k hn i 0
  · let φ : layerAut n k := ⟨shift n k i,shift_mem_layerAut n k i⟩
    let ψ : layerAut n k := ⟨swapScale n k hn hsq,swapScale_mem_layerAut n k hn hsq⟩
    refine ⟨φ*ψ,?_⟩
    apply Subtype.ext
    change s(shift n k i (swapScale n k hn hsq (false,0)),
      shift n k i (swapScale n k hn hsq (false,0+1)))=
      s((true,i),(true,i+↑k))
    simp only [swapScale_apply,shift_apply,Bool.not_false,mul_zero,zero_add,mul_one]
    rw [add_comm (k : ZMod (n)) i]

@[instance_reducible] def layerEdgeAction (n k : ℕ) [NeZero (n)] : MulAction (layerAut n k) (graph n k).edgeSet :=
  autEdgeAction (graph n k) (layerAut n k).subtype

theorem cycles_transitive (n k : ℕ) [NeZero (n)] (hn : 3 ≤ n) (hsq : (k : ZMod (n))^2=1 ∨ (k : ZMod (n))^2= -1)
    (hk : (k : ZMod (n)) ≠ 0) (x y : (graph n k).edgeSet)
    (hx : x ∈ (spokes n k)ᶜ) (hy : y ∈ (spokes n k)ᶜ) :
    ∃ φ : layerAut n k,φ.val.mapEdgeSet x=y := by
  let _ := layerEdgeAction n k
  obtain ⟨φ,hφ⟩ := cycle_edge_reachable_from_outer_zero n k hn hsq hk x hx
  obtain ⟨ψ,hψ⟩ := cycle_edge_reachable_from_outer_zero n k hn hsq hk y hy
  change φ • outerEdge n k hn 0=x at hφ
  change ψ • outerEdge n k hn 0=y at hψ
  refine ⟨ψ*φ⁻¹,?_⟩
  change (ψ*φ⁻¹) • x=y
  rw [mul_smul,← hφ,inv_smul_smul,hψ]

#print axioms spokes_card
#print axioms edge_classification
#print axioms mk_mem_spokes_iff
#print axioms two_ne_zero
#print axioms spokes_stable
#print axioms cycles_stable
#print axioms spokes_eq_filter
#print axioms spokes_transitive
#print axioms cycles_card
#print axioms cycles_transitive
end
end GillibertFairTraversal.GeneralizedPetersen.SquareActions
