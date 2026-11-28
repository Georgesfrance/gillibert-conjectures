import FairBalancedGaussianOneOpenedPaths
import FairFiniteHamiltonianList

/-! SOURCE ONLY. The actual global list, its disjointness, coverage and chain. -/
namespace GillibertFairTraversal.BalancedGaussianOne
open SimpleGraph

noncomputable def orderedBlock (T : ℕ) (hT : 0 < T) (j : Fin T) :
    List (Bool × ZMod (vertexModulus T)) :=
  List.ofFn (openedVertex T hT (Fin.rev j))

noncomputable def highVertexList (T : ℕ) (hT : 0 < T) :
    List (Bool × ZMod (vertexModulus T)) :=
  [(true,0),(false,0)] ++ (List.ofFn (orderedBlock T hT)).flatten

theorem orderedBlock_ne_nil (T : ℕ) (hT : 0 < T) (j : Fin T) :
    orderedBlock T hT j≠[] := by
  intro h
  have hh := congrArg List.length h
  simp only [orderedBlock,List.length_ofFn,List.length_nil] at hh
  unfold cycleSize at hh
  omega

theorem orderedBlock_nodup (T : ℕ) (hT : 0 < T) (j : Fin T) :
    (orderedBlock T hT j).Nodup :=
  List.nodup_ofFn.mpr (openedVertex_injective T hT (Fin.rev j))

theorem openedVertex_nonzero (T : ℕ) (hT : 0 < T) (d : Fin T)
    (i : Fin (cycleSize d.val)) : (openedVertex T hT d i).2≠0 :=
  (cycleVertexAt T hT d (openedIndex d.val i)).2.property

theorem openedVertex_joint_injective (T : ℕ) (hT : 0 < T)
    (d e : Fin T) (i : Fin (cycleSize d.val)) (j : Fin (cycleSize e.val))
    (he : openedVertex T hT d i=openedVertex T hT e j) :
    d=e := by
  have hv : cycleVertexAt T hT d (openedIndex d.val i)=
      cycleVertexAt T hT e (openedIndex e.val j) := by
    refine Prod.ext ?_ ?_
    · exact congrArg (fun z : Bool × ZMod (vertexModulus T) => z.1) he
    · apply Subtype.ext
      exact congrArg (fun z : Bool × ZMod (vertexModulus T) => z.2) he
  have hh : (⟨d,openedIndex d.val i⟩ : Σ f : Fin T, Fin (cycleSize f.val)) =
      ⟨e,openedIndex e.val j⟩ := allCycleVertex_injective T hT hv
  exact congrArg Sigma.fst hh

theorem orderedBlocks_disjoint (T : ℕ) (hT : 0 < T) (i j : Fin T) (hij : i≠j) :
    List.Disjoint (orderedBlock T hT i) (orderedBlock T hT j) := by
  intro v hi hj
  obtain ⟨a,ha⟩ := List.mem_ofFn.mp hi
  obtain ⟨b,hb⟩ := List.mem_ofFn.mp hj
  have hh := openedVertex_joint_injective T hT (Fin.rev i) (Fin.rev j) a b (ha.trans hb.symm)
  exact hij (Fin.revPerm.injective hh)

theorem highVertexList_nodup (T : ℕ) (hT : 0 < T) :
    (highVertexList T hT).Nodup := by
  have hb : (List.ofFn (orderedBlock T hT)).flatten.Nodup := by
    apply List.nodup_flatten.mpr
    constructor
    · intro l hl
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hl
      exact orderedBlock_nodup T hT j
    · apply List.pairwise_ofFn.mpr
      intro i j hij
      exact orderedBlocks_disjoint T hT i j (ne_of_lt hij)
  apply List.nodup_append.mpr
  refine ⟨by simp,hb,?_⟩
  intro v hv w hw hvw
  subst w
  obtain ⟨l,hl,hv'⟩ := List.mem_flatten.mp hw
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hl
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hv'
  have hn := openedVertex_nonzero T hT (Fin.rev j) i
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl <;> simp_all

theorem highVertexList_covers (T : ℕ) (hT : 0 < T)
    (v : Bool × ZMod (vertexModulus T)) : v∈highVertexList T hT := by
  by_cases hz : v.2=0
  · rcases v with ⟨b,z⟩
    cases b <;> simp_all [highVertexList]
  · obtain ⟨⟨d,i⟩,he⟩ := allCycleVertex_surjective T hT (v.1,⟨v.2,hz⟩)
    obtain ⟨j,rfl⟩ := Fin.revPerm.surjective d
    let a := (openedIndex (Fin.rev j).val).symm i
    apply List.mem_append_right
    apply List.mem_flatten.mpr
    refine ⟨orderedBlock T hT j,List.mem_ofFn.mpr ⟨j,rfl⟩,?_⟩
    apply List.mem_ofFn.mpr
    refine ⟨a,?_⟩
    have hv := congrArg (fun z : Bool × {z : ZMod (vertexModulus T) // z≠0} =>
      (z.1,z.2.val)) he
    have hiEq : openedIndex (Fin.rev j).val a = i :=
      (openedIndex (Fin.rev j).val).apply_symm_apply i
    change actualCycleVertex T hT (Fin.rev j) (openedIndex (Fin.rev j).val a) = v
    rw [hiEq]
    exact hv

theorem reversed_startLabel (T : ℕ) (hT : 0 < T) (j : Fin T) :
    startLabel T (Fin.rev j).val=2*(j.val:ℤ)+1 := by
  have he : j.val+(Fin.rev j).val+1=T := by simp [Fin.rev]; omega
  have hh : (j.val:ℤ)+(Fin.rev j).val+1=T := by exact_mod_cast he
  unfold startLabel
  linarith

theorem orderedBlock_head (T : ℕ) (hT : 0 < T) (j : Fin T) :
    (orderedBlock T hT j).head (orderedBlock_ne_nil T hT j)=
      (false,((2*j.val+1:ℕ):ZMod (vertexModulus T))) := by
  simp only [orderedBlock,List.head_ofFn,openedVertex_first,reversed_startLabel T hT j]
  push_cast
  rfl

theorem orderedBlock_last (T : ℕ) (hT : 0 < T) (j : Fin T) :
    (orderedBlock T hT j).getLast (orderedBlock_ne_nil T hT j)=
      (false,((2*j.val+2:ℕ):ZMod (vertexModulus T))) := by
  simp only [orderedBlock,List.getLast_ofFn,openedVertex_last,reversed_startLabel T hT j]
  push_cast
  ring_nf

theorem orderedBlock_chain (T : ℕ) (hT : 0 < T) (j : Fin T) :
    (orderedBlock T hT j).IsChain
      (GeneralizedPetersen.graph (vertexModulus T) (innerParameter T)).Adj :=
  List.isChain_ofFn.mpr (openedVertex_adj T hT (Fin.rev j))

theorem orderedBlock_bridge (T : ℕ) (hT : 0 < T) (j : ℕ) (hj : j+1<T) :
    ∀ x∈(orderedBlock T hT ⟨j,by omega⟩).getLast?,
      ∀ y∈(orderedBlock T hT ⟨j+1,hj⟩).head?,
      (GeneralizedPetersen.graph (vertexModulus T) (innerParameter T)).Adj x y := by
  intro x hx y hy
  rw [List.getLast?_eq_getLast (orderedBlock_ne_nil T hT _),orderedBlock_last] at hx
  rw [List.head?_eq_head (orderedBlock_ne_nil T hT _),orderedBlock_head] at hy
  simp only [Option.mem_some_iff] at hx hy
  subst x
  subst y
  convert GeneralizedPetersen.outer_adj (vertexModulus T) (innerParameter T)
    (by have := (actual_parameters T hT).1; omega) ((2*j+2:ℕ):ZMod (vertexModulus T)) using 1 <;>
    push_cast <;> ring

theorem highVertexList_chain (T : ℕ) (hT : 0 < T) :
    (highVertexList T hT).IsChain
      (GeneralizedPetersen.graph (vertexModulus T) (innerParameter T)).Adj := by
  let G := GeneralizedPetersen.graph (vertexModulus T) (innerParameter T)
  have hn : []∉List.ofFn (orderedBlock T hT) := by
    intro he
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp he
    exact orderedBlock_ne_nil T hT j hj
  have hc : ((List.ofFn (orderedBlock T hT)).flatten).IsChain G.Adj := by
    apply (List.isChain_flatten hn).mpr
    constructor
    · intro l hl
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hl
      exact orderedBlock_chain T hT j
    · exact List.isChain_ofFn.mpr (orderedBlock_bridge T hT)
  apply List.IsChain.append (l₁ := [(true,0),(false,0)])
    (by simpa using (GeneralizedPetersen.spoke_adj _ _ (0:ZMod (vertexModulus T))).symm) hc
  intro x hx y hy
  simp at hx
  subst x
  have hfirst : (List.ofFn (orderedBlock T hT)).flatten.head?=
      (orderedBlock T hT ⟨0,hT⟩).head? := by
    have he : List.ofFn (orderedBlock T hT)=
        orderedBlock T hT ⟨0,hT⟩::(List.ofFn (orderedBlock T hT)).drop 1 := by
      have hh := List.drop_eq_getElem_cons
        (l := List.ofFn (orderedBlock T hT)) (i := 0) (by simpa using hT)
      have hget : (List.ofFn (orderedBlock T hT))[0]'(by simpa using hT) =
          orderedBlock T hT ⟨0,hT⟩ := List.getElem_ofFn _
      rw [List.drop_zero,hget] at hh
      simpa only [Nat.zero_add] using hh
    rw [he,List.flatten_cons,List.head?_append_of_ne_nil _ (orderedBlock_ne_nil T hT _)]
  rw [hfirst,List.head?_eq_head (orderedBlock_ne_nil T hT _),orderedBlock_head] at hy
  simp only [Option.mem_some_iff] at hy
  subst y
  simpa using GeneralizedPetersen.outer_adj (vertexModulus T) (innerParameter T)
    (by have := (actual_parameters T hT).1; omega) (0:ZMod (vertexModulus T))

noncomputable def highWalk (T : ℕ) (hT : 0 < T) :
    Σ a : Bool × ZMod (vertexModulus T),Σ b : Bool × ZMod (vertexModulus T),
      (GeneralizedPetersen.graph (vertexModulus T) (innerParameter T)).Walk a b :=
  walkFromList _ (highVertexList T hT) (by simp [highVertexList]) (highVertexList_chain T hT)

theorem highWalk_isHamiltonian (T : ℕ) (hT : 0 < T) :
    (highWalk T hT).2.2.IsHamiltonian :=
  walkFromList_isHamiltonian _ _ _ _ (highVertexList_nodup T hT) (highVertexList_covers T hT)

#print axioms highVertexList_nodup
#print axioms highVertexList_covers
#print axioms highVertexList_chain
#print axioms highWalk_isHamiltonian
end GillibertFairTraversal.BalancedGaussianOne
