import FairSnakeLayers
import Mathlib.Data.List.ChainOfFn
import Mathlib.Data.List.FinRange
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace GillibertFairTraversal.SnakeCosets
open SnakeLayers
variable {A : Type*} [AddCommGroup A] [Finite A] (H : AddSubgroup A) (g : A)

private abbrev Index := Fin (addOrderOf (QuotientAddGroup.mk' H g))

private def coord (p : Index H g × H) : A := p.1.val • g + p.2.val

omit [Finite A] in
private theorem coord_injective : Function.Injective (coord H g) := by
  rintro ⟨i,h⟩ ⟨j,k⟩ eq
  change i.val • g + h.val = j.val • g + k.val at eq
  have eq' := congrArg (QuotientAddGroup.mk' H) eq
  have zero (x : H) : QuotientAddGroup.mk' H x.val = 0 := (QuotientAddGroup.eq_zero_iff _).mpr x.property
  simp only [map_add, map_nsmul, zero, add_zero] at eq'
  have ij : i = j := Fin.ext (nsmul_injOn_Iio_addOrderOf i.isLt j.isLt eq')
  subst j
  congr 1
  exact Subtype.ext (add_left_cancel eq)

noncomputable def traversal (l : List H) : List A :=
  (snake (List.ofFn (id : Index H g → _)) l).map (coord H g)

omit [Finite A] in
theorem traversal_nodup {l : List H} (hl : l.Nodup) : (traversal H g l).Nodup :=
  (nodup_snake (List.nodup_ofFn_ofInjective Function.injective_id) hl).map (coord_injective H g)

theorem traversal_mem {l : List H} (full : ∀ h, h ∈ l) (x : A) :
    x ∈ traversal H g l ↔ QuotientAddGroup.mk' H x ∈ AddSubgroup.zmultiples (QuotientAddGroup.mk' H g) := by
  let q := QuotientAddGroup.mk' H
  let e := finEquivZMultiples (isOfFinAddOrder_of_finite (q g))
  have image (i : Index H g) : (e i).val = i.val • q g := rfl
  constructor
  · rintro hx
    obtain ⟨⟨i,h⟩,_,rfl⟩ := List.mem_map.mp hx
    change q (i.val • g + h.val) ∈ _
    have hz : q h.val = 0 := (QuotientAddGroup.eq_zero_iff _).mpr h.property
    simpa only [map_add, map_nsmul, hz, add_zero, ← image] using (e i).property
  · intro hx
    obtain ⟨i,hi⟩ := e.surjective ⟨q x,hx⟩
    have hi' : i.val • q g = q x := (image i).symm.trans (congrArg Subtype.val hi)
    have hh : x - i.val • g ∈ H := by
      apply (QuotientAddGroup.eq_zero_iff _).mp
      change q (x - i.val • g) = 0
      simp [hi']
    let h : H := ⟨_,hh⟩
    apply List.mem_map.mpr
    refine ⟨(i,h),(mem_snake _ _ _ _).mpr ⟨List.mem_ofFn.mpr ⟨i,rfl⟩,full _⟩,?_⟩
    change i.val • g + (x - i.val • g) = x
    simp

omit [Finite A] in
theorem traversal_chain (S : Set A) (symm : ∀ x ∈ S, -x ∈ S) (hg : g ∈ S)
    {l : List H} (hl : l.IsChain (fun x y => y.val - x.val ∈ S)) :
    (traversal H g l).IsChain (fun x y => y - x ∈ S) := by
  let R (i j : Index H g) := j.val = i.val + 1
  have hr : (List.ofFn (id : Index H g → _)).IsChain R :=
    List.isChain_ofFn.mpr (fun _ _ => rfl)
  have hs {x y : H} (hy : y.val - x.val ∈ S) : x.val - y.val ∈ S := by
    simpa using symm _ hy
  apply List.isChain_map_of_isChain (coord H g) _ (chain_snake hs hr hl)
  rintro ⟨i,x⟩ ⟨j,y⟩ (⟨rfl,h⟩ | ⟨h,rfl⟩)
  · simpa [coord, add_sub_add_left_eq_sub] using h
  · change (j.val • g + x.val) - (i.val • g + x.val) ∈ S
    change j.val = i.val + 1 at h
    simpa [h,add_smul] using hg

/-- Adjoining a generator expands the traversed vertex set to precisely the
generated subgroup, even when the quotient is a proper part of the ambient group. -/
theorem traversal_mem_generated {l : List H} (full : ∀ h, h ∈ l) (x : A) :
    x ∈ traversal H g l ↔ x ∈ H ⊔ AddSubgroup.zmultiples g := by
  rw [traversal_mem H g full]
  let q := QuotientAddGroup.mk' H
  let K := H ⊔ AddSubgroup.zmultiples g
  constructor
  · rintro ⟨z,hz⟩
    have hh : x - z • g ∈ H := by
      apply (QuotientAddGroup.eq_zero_iff _).mp
      change q (x - z • g) = 0
      simp only [map_sub,map_zsmul]
      exact sub_eq_zero.mpr hz.symm
    have h1 : x - z • g ∈ K := (show H ≤ K from le_sup_left) hh
    have h2 : z • g ∈ K := (show AddSubgroup.zmultiples g ≤ K from le_sup_right) ⟨z,rfl⟩
    simpa using K.add_mem h1 h2
  · intro hx
    have incl : K ≤ (AddSubgroup.zmultiples (q g)).comap q := by
      apply sup_le
      · intro a ha
        change q a ∈ AddSubgroup.zmultiples (q g)
        have eq : q a = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ha
        rw [eq]
        exact AddSubgroup.zero_mem _
      · rintro _ ⟨z,rfl⟩
        exact ⟨z,(map_zsmul q z g).symm⟩
    exact incl hx

/-- Sum an edge weight over consecutive vertices in a list. -/
def pathWeight {B : Type*} (w : B → B → ℕ) : List B → ℕ
  | [] | [_] => 0
  | x :: y :: ys => w x y + pathWeight w (y :: ys)

private theorem append_lower {B : Type*} (w : B → B → ℕ) (l r : List B) :
    pathWeight w l + pathWeight w r ≤ pathWeight w (l ++ r) := by
  induction l with
  | nil => simp [pathWeight]
  | cons x xs ih =>
    cases xs with
    | nil => cases r <;> simp [pathWeight]
    | cons y ys =>
      simp only [List.cons_append,pathWeight] at *
      omega

private theorem snoc_weight {B : Type*} (w : B → B → ℕ) (xs : List B) (y x : B) :
    pathWeight w (xs ++ [y,x]) = pathWeight w (xs ++ [y]) + w y x := by
  induction xs with
  | nil => simp [pathWeight]
  | cons a as ih =>
    cases as with
    | nil => simp [pathWeight]
    | cons b bs => simp only [List.cons_append,pathWeight] at *; omega

private theorem reverse_weight {B : Type*} (w : B → B → ℕ) (sym : ∀ a b, w a b = w b a)
    (l : List B) : pathWeight w l.reverse = pathWeight w l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      rw [List.reverse_cons,List.reverse_cons,List.append_assoc]
      change pathWeight w (ys.reverse ++ [y,x]) = _
      rw [snoc_weight, ← List.reverse_cons, ih, sym y x]
      simp [pathWeight, Nat.add_comm]

private theorem weight_map {B C : Type*} (f : B → C) (w : C → C → ℕ) (l : List B) :
    pathWeight w (l.map f) = pathWeight (fun x y => w (f x) (f y)) l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => simpa only [List.map_cons,pathWeight] using congrArg (w (f x) (f y) + ·) ih

omit [Finite A] in
theorem traversal_weight_lower (w : A → ℕ) (sym : ∀ a, w (-a) = w a) (l : List H) :
    addOrderOf (QuotientAddGroup.mk' H g) * pathWeight (fun x y : H => w (y.val - x.val)) l ≤
      pathWeight (fun x y => w (y-x)) (traversal H g l) := by
  let W (x y : H) := w (y.val - x.val)
  have sw (x y : H) : W x y = W y x := by
    simpa [W] using sym (x.val - y.val)
  have aux (rows : List (Index H g)) (bs : List H) :
      rows.length * pathWeight W bs ≤
        pathWeight (fun x y => w (y-x)) ((snake rows bs).map (coord H g)) := by
    induction rows generalizing bs with
    | nil => simp
    | cons a as ih =>
      simp only [snake,List.map_append,List.map_map,List.length_cons,Nat.succ_mul]
      apply le_trans _ (append_lower _ _ _)
      rw [weight_map]
      have row : (fun x y : H => w (coord H g ((Prod.mk a) y) - coord H g ((Prod.mk a) x))) = W := by
        funext x y
        simp [coord,W]
      change _ ≤ pathWeight (fun x y : H => w (coord H g (a,y) - coord H g (a,x))) bs + _
      rw [row,Nat.add_comm (as.length * _)]
      apply Nat.add_le_add_left
      simpa only [reverse_weight W sw] using ih bs.reverse
  simpa only [List.length_ofFn,W,traversal] using aux (List.ofFn (id : Index H g → _)) l

/-- When a price threshold contains every allowed step, its count is
the whole path length. This starts the induction for that threshold. -/
theorem pathWeight_of_chain {B : Type*} (w : B → B → ℕ) {l : List B}
    (hc : l.IsChain (fun x y => w x y = 1)) :
    pathWeight w l = l.length - 1 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      rw [pathWeight,(List.isChain_cons_cons.mp hc).1,ih hc.tail]
      simp [Nat.add_comm]

/-- A vertex list covering exactly one subgroup, with each vertex used once. -/
structure Tour (A : Type*) [AddCommGroup A] where
  carrier : AddSubgroup A
  vertices : List A
  uniqueVertices : vertices.Nodup
  covers : ∀ x, x ∈ vertices ↔ x ∈ carrier

namespace Tour
variable {A : Type*} [AddCommGroup A] [Finite A]

private def inside (T : Tour A) : List T.carrier :=
  T.vertices.attachWith _ (fun x hx => (T.covers x).mp hx)

omit [Finite A] in
private theorem inside_map (T : Tour A) : T.inside.map Subtype.val = T.vertices :=
  List.attachWith_map_subtype_val _

noncomputable def extend (T : Tour A) (g : A) : Tour A where
  carrier := T.carrier ⊔ AddSubgroup.zmultiples g
  vertices := traversal T.carrier g T.inside
  uniqueVertices := traversal_nodup _ _ (List.Nodup.of_map (f := Subtype.val)
    (by rw [inside_map]; exact T.uniqueVertices))
  covers := traversal_mem_generated _ _ (fun h =>
    (List.mem_attachWith _ _).mpr ((T.covers h.val).mpr h.property))

noncomputable def follow (T : Tour A) (gs : List A) : Tour A :=
  gs.foldl extend T

private theorem snake_length {B C : Type*} (as : List B) (bs : List C) :
    (snake as bs).length = as.length * bs.length := by
  induction as generalizing bs with
  | nil => simp [snake]
  | cons a as ih => simp [snake,ih,Nat.succ_mul,Nat.add_comm]

/-- One multiplicity works simultaneously for all symmetric direction weights
through an arbitrary list of generator extensions. -/
theorem follow_preserves_weights (T : Tour A) (gs : List A) :
    ∃ k : ℕ, (T.follow gs).vertices.length = k * T.vertices.length ∧
    ∀ (w : A → ℕ), (∀ x, w (-x) = w x) →
      k * pathWeight (fun x y => w (y-x)) T.vertices ≤
        pathWeight (fun x y => w (y-x)) (T.follow gs).vertices := by
  induction gs generalizing T with
  | nil => exact ⟨1,by simp [follow],fun _ _ => by simp [follow]⟩
  | cons g gs ih =>
    let q := addOrderOf (QuotientAddGroup.mk' T.carrier g)
    have len : (T.extend g).vertices.length = q * T.vertices.length := by
      simp only [extend,traversal,List.length_map,snake_length,List.length_ofFn,inside,List.length_attachWith,q]
    obtain ⟨k,hk,bound⟩ := ih (T.extend g)
    refine ⟨k*q,?_,?_⟩
    · change ((T.extend g).follow gs).vertices.length = _
      rw [hk,len,Nat.mul_assoc]
    · intro w sym
      have first := traversal_weight_lower T.carrier g w sym T.inside
      have ident := weight_map (Subtype.val : T.carrier → A) (fun x y => w (y-x)) T.inside
      rw [inside_map] at ident
      rw [← ident] at first
      exact (Nat.mul_assoc k q _ ▸ Nat.mul_le_mul_left k first).trans (bound w sym)

theorem follow_chain (T : Tour A) (gs : List A) (S : Set A)
    (sym : ∀ x ∈ S, -x ∈ S) (allowed : ∀ g ∈ gs, g ∈ S)
    (start : T.vertices.IsChain (fun x y => y-x ∈ S)) :
    (T.follow gs).vertices.IsChain (fun x y => y-x ∈ S) := by
  induction gs generalizing T with
  | nil => exact start
  | cons g gs ih =>
    apply ih (T.extend g) (fun x hx => allowed x (by simp [hx]))
    apply traversal_chain T.carrier g S sym (allowed g (by simp))
    rw [← T.inside_map,List.isChain_map] at start
    exact start

def origin : Tour A where
  carrier := ⊥
  vertices := [0]
  uniqueVertices := by simp
  covers := by simp

theorem mem_follow_carrier (T : Tour A) (gs : List A) (x : A) (hx : x ∈ T.carrier ∨ x ∈ gs) :
    x ∈ (T.follow gs).carrier := by
  induction gs generalizing T with
  | nil => simpa [follow] using hx
  | cons a as ih =>
    apply ih (T.extend a)
    rcases hx with old | new
    · exact Or.inl ((show T.carrier ≤ (T.extend a).carrier from le_sup_left) old)
    · rcases List.mem_cons.mp new with rfl | later
      · exact Or.inl ((show AddSubgroup.zmultiples x ≤ (T.extend x).carrier from le_sup_right)
          (AddSubgroup.mem_zmultiples x))
      · exact Or.inr later

/-- The same ordered tour meets the proportional quota for every inverse-closed
prefix of a list of distinct, nonzero directions. -/
theorem ordered_prefix_quota [DecidableEq A] (pre post : List A)
    (distinct : pre.Nodup) (nonzero : (0 : A) ∉ pre)
    (closed : ∀ x, -x ∈ pre ↔ x ∈ pre) :
    let P := (origin (A := A)).follow (pre ++ post)
    let w := fun x y : A => if y-x ∈ pre then 1 else 0
    (P.vertices.length - 1) * pre.length ≤
      (pre.length + post.length) * pathWeight w P.vertices := by
  let T := (origin (A := A)).follow pre
  let W (x : A) : ℕ := if x ∈ pre then 1 else 0
  have sw (x : A) : W (-x) = W x := by simp [W,closed]
  have chain : T.vertices.IsChain (fun x y => y-x ∈ pre) :=
    follow_chain origin pre {x | x ∈ pre} (fun x hx => (closed x).mpr hx)
      (fun _ h => h) (by simp [origin])
  have initial : pathWeight (fun x y => W (y-x)) T.vertices = T.vertices.length-1 :=
    pathWeight_of_chain _ (chain.imp (fun _ _ h => by simp [W,h]))
  have sub : (0 :: pre).toFinset ⊆ T.vertices.toFinset := by
    intro x hx
    apply List.mem_toFinset.mpr
    apply (T.covers x).mpr
    apply mem_follow_carrier
    rcases List.mem_cons.mp (List.mem_toFinset.mp hx) with rfl | h
    · exact Or.inl (AddSubgroup.zero_mem _)
    · exact Or.inr h
  have cap := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup (List.nodup_cons.mpr ⟨nonzero,distinct⟩),
      List.toFinset_card_of_nodup T.uniqueVertices,List.length_cons] at cap
  change ((origin.follow (pre ++ post)).vertices.length-1)*pre.length ≤ _
  have split : (origin (A := A)).follow (pre ++ post) = T.follow post := List.foldl_append ..
  rw [split]
  change ((T.follow post).vertices.length-1)*pre.length ≤
    (pre.length+post.length)*pathWeight (fun x y => W (y-x)) (T.follow post).vertices
  cases post with
  | nil => simp [follow,initial,Nat.mul_comm]
  | cons a tail =>
    obtain ⟨k,len,hk⟩ := follow_preserves_weights T (a::tail)
    have lower := hk W sw
    rw [initial] at lower
    refine le_trans ?_ (Nat.mul_le_mul_left _ lower)
    rw [len]
    have hh : T.vertices.length-1+1 = T.vertices.length := by omega
    have one : T.vertices.length*pre.length ≤ (pre.length+1)*(T.vertices.length-1) := by
      conv_lhs => rw [← hh, Nat.add_mul]
      rw [Nat.add_mul, Nat.mul_comm pre.length]
      simp only [Nat.one_mul]
      omega
    calc
      _ ≤ (k*T.vertices.length)*pre.length := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ = k*(T.vertices.length*pre.length) := Nat.mul_assoc _ _ _
      _ ≤ k*((pre.length+1)*(T.vertices.length-1)) := Nat.mul_le_mul_left _ one
      _ = (pre.length+1)*(k*(T.vertices.length-1)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (by simp)

private theorem split_threshold {B : Type*} (price : B → ℕ) (i : ℕ) (ds : List B)
    (order : ds.Pairwise (fun x y => price y ≤ price x)) :
    ∃ pre post, ds = pre ++ post ∧ ∀ x, x ∈ pre ↔ x ∈ ds ∧ i < price x := by
  induction ds with
  | nil => exact ⟨[],[],rfl,by simp⟩
  | cons a ds ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp order
    by_cases high : i < price a
    · obtain ⟨pre,post,eq,mem⟩ := ih tail
      refine ⟨a::pre,post,by simp [eq],?_⟩
      intro x
      simp only [List.mem_cons,mem]
      grind
    · refine ⟨[],a::ds,rfl,?_⟩
      intro x
      simp only [List.not_mem_nil,false_iff,not_and,List.mem_cons]
      rintro (rfl | hx)
      · exact high
      · have := head x hx
        omega

theorem ordered_threshold_quota [DecidableEq A] (ds : List A) (price : A → ℕ)
    (distinct : ds.Nodup) (nonzero : (0 : A) ∉ ds)
    (closed : ∀ x, -x ∈ ds ↔ x ∈ ds) (sym : ∀ x, price (-x) = price x)
    (order : ds.Pairwise (fun x y => price y ≤ price x)) (i : ℕ) :
    let P := (origin (A := A)).follow ds
    (P.vertices.length-1)*(ds.filter (fun x => decide (i < price x))).length ≤
      ds.length * pathWeight (fun x y => if y-x ∈ ds ∧ i < price (y-x) then 1 else 0) P.vertices := by
  obtain ⟨pre,post,eq,mem⟩ := split_threshold price i ds order
  have nd : pre.Nodup := (List.nodup_append.mp (eq ▸ distinct)).1
  have nz : (0 : A) ∉ pre := fun h => nonzero ((mem _).mp h).1
  have cl (x : A) : -x ∈ pre ↔ x ∈ pre := by simp only [mem,closed,sym]
  have h := ordered_prefix_quota pre post nd nz cl
  have seteq : (ds.filter (fun x => decide (i < price x))).toFinset = pre.toFinset := by
    ext x
    simp [mem]
  have lengths := congrArg Finset.card seteq
  rw [List.toFinset_card_of_nodup (distinct.filter _),List.toFinset_card_of_nodup nd] at lengths
  have total := congrArg List.length eq
  simp only [List.length_append] at total
  rw [← lengths] at total
  simpa only [← eq,← lengths,← total,mem] using h

#print axioms ordered_threshold_quota

#print axioms ordered_prefix_quota

end Tour
#print axioms Tour.follow_preserves_weights
#print axioms Tour.follow_chain

#print axioms pathWeight_of_chain
#print axioms traversal_weight_lower

#print axioms traversal_mem_generated
#print axioms traversal_nodup
#print axioms traversal_mem
#print axioms traversal_chain
end GillibertFairTraversal.SnakeCosets
