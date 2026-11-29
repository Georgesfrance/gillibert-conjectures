import TruncationReduction

namespace GillibertFairTraversal.StrongSnake
open SimpleGraph Finset
variable {U V I J : Type} [DecidableEq U] [DecidableEq V]
  {G : SimpleGraph U} {H : SimpleGraph V}

/-- Phase false swaps consecutive ranks 0 and 1, 2 and 3, ... .
Phase true starts instead at ranks 1 and 2. -/
def rankEdges {b d : V} (q : H.Walk b d) (phase : Bool) : Finset (Sym2 V) :=
  (univ.filter (fun r : Fin q.edges.length=>decide (r.val%2=1)=phase)).image q.edges.get

theorem rankEdges_partition {b d : V} (q : H.Walk b d) (hq : q.IsTrail) (e : Sym2 V) :
    (∃! phase,e∈rankEdges q phase) ↔ e∈q.edges := by
  constructor
  · rintro ⟨phase,he,_⟩
    obtain ⟨r,_,rfl⟩ := mem_image.mp he
    exact List.get_mem _ _
  · intro he
    obtain ⟨r,eq⟩ := List.mem_iff_get.mp he
    refine ⟨decide (r.val%2=1),mem_image.mpr ⟨r,by simp,eq⟩,?_⟩
    intro other h
    obtain ⟨s,keep,es⟩ := mem_image.mp h
    have sr := hq.edges_nodup.injective_get (es.trans eq.symm)
    subst s
    exact (mem_filter.mp keep).2.symm

/-- These are the two product diagonals obtained when the ranks of a horizontal
step are transposed on exactly one side of a vertical rank pair. -/
def cellDiagonals (u u' : U) (v v' : V) : Finset (Sym2 (U×V)) :=
  {s((u,v),(u',v')),s((u,v'),(u',v))}

theorem cellDiagonals_card {u u' : U} {v v' : V} (hu : u≠u') (hv : v≠v') :
    (cellDiagonals u u' v v').card=2 := by
  apply card_pair
  intro eq
  rcases Sym2.eq_iff.mp eq with h|h
  · exact hv (congrArg Prod.snd h.1)
  · exact hu (congrArg Prod.fst h.1)

theorem mem_cellDiagonals_iff {u u' : U} {v v' : V} (z : Sym2 (U×V)) :
    z∈cellDiagonals u u' v v' ↔ z.map Prod.fst=s(u,u') ∧ z.map Prod.snd=s(v,v') := by
  induction z using Sym2.ind with
  | _ a b =>
    rcases a with ⟨x,y⟩; rcases b with ⟨x',y'⟩
    simp only [cellDiagonals,mem_insert,mem_singleton,Sym2.map_mk,Sym2.eq_iff,Prod.mk.injEq]
    tauto

/-- A diagonal belongs to the pattern of a pair of walks if it is produced by
a consecutive first-factor step and a selected second-factor transposition. -/
def diagonalPattern {a c : U} {b d : V} (p : G.Walk a c) (q : H.Walk b d) (phase : Bool)
    (z : Sym2 (U×V)) : Prop :=
  ∃ u u' v v', s(u,u')∈p.edges ∧ s(v,v')∈rankEdges q phase ∧ z∈cellDiagonals u u' v v'

theorem diagonalPattern_iff {a c : U} {b d : V} (p : G.Walk a c) (q : H.Walk b d) (phase : Bool)
    (z : Sym2 (U×V)) : diagonalPattern p q phase z ↔ z.map Prod.fst∈p.edges ∧ z.map Prod.snd∈rankEdges q phase := by
  constructor
  · rintro ⟨u,u',v,v',hp,hq,h⟩
    obtain ⟨left,right⟩ := (mem_cellDiagonals_iff z).mp h
    rw [left,right]
    exact ⟨hp,hq⟩
  · induction z using Sym2.ind with
    | _ a b =>
      rintro ⟨hp,hq⟩
      exact ⟨a.1,b.1,a.2,b.2,hp,hq,(mem_cellDiagonals_iff _).mpr ⟨rfl,rfl⟩⟩

theorem fair_factor_diagonal_multiplicity [Fintype I] [Fintype J]
    (a b : I → U) (c d : J → V) (P : ∀i,G.Walk (a i) (b i)) (Q : ∀j,H.Walk (c j) (d j))
    (trail : ∀j,(Q j).IsTrail) (k l : ℕ)
    (first : ∀ e ∈ G.edgeSet,(univ.filter fun i=>e∈(P i).edges).card=k)
    (second : ∀ e ∈ H.edgeSet,(univ.filter fun j=>e∈(Q j).edges).card=l)
    (z : Sym2 (U×V)) (left : z.map Prod.fst ∈ G.edgeSet) (right : z.map Prod.snd ∈ H.edgeSet) :
    ∃ T : Finset ((I×J)×Bool),
      (∀i j phase,((i,j),phase)∈T ↔ diagonalPattern (P i) (Q j) phase z) ∧ T.card=k*l := by
  classical
  let A := univ.filter (fun i=>z.map Prod.fst∈(P i).edges)
  let B := univ.filter (fun j=>z.map Prod.snd∈(Q j).edges)
  let T := univ.filter (fun t : (I×J)×Bool=>diagonalPattern (P t.1.1) (Q t.1.2) t.2 z)
  have lookup {i j phase} : ((i,j),phase)∈T ↔ z.map Prod.fst∈(P i).edges ∧ z.map Prod.snd∈rankEdges (Q j) phase := by
    simp [T,diagonalPattern_iff]
  refine ⟨T,fun i j phase=>by simp [T],?_⟩
  have eq : T.card=(A×ˢB).card := by
    apply card_bij (fun t _=>t.1)
    · rintro ⟨⟨i,j⟩,phase⟩ ht
      obtain ⟨hi,hj⟩ := lookup.mp ht
      obtain ⟨r,_,eq⟩ := mem_image.mp hj
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hi⟩,mem_filter.mpr ⟨mem_univ _,eq ▸ List.get_mem _ _⟩⟩
    · rintro ⟨⟨i,j⟩,phase⟩ ht ⟨⟨i',j'⟩,other⟩ ht' eq
      cases eq
      obtain ⟨_,h⟩ := lookup.mp ht
      obtain ⟨_,h'⟩ := lookup.mp ht'
      obtain ⟨r,_,eq⟩ := mem_image.mp h
      have once := (rankEdges_partition (Q j) (trail j) _).mpr (eq ▸ List.get_mem _ _)
      rw [once.unique h h']
    · rintro ⟨i,j⟩ h
      obtain ⟨ha,hb⟩ := mem_product.mp h
      obtain ⟨phase,hp,_⟩ := (rankEdges_partition (Q j) (trail j) _).mpr (mem_filter.mp hb).2
      exact ⟨((i,j),phase),lookup.mpr ⟨(mem_filter.mp ha).2,hp⟩,rfl⟩
  rw [eq,card_product]
  exact congrArg₂ (·*·) (first _ left) (second _ right)

#print axioms fair_factor_diagonal_multiplicity
end GillibertFairTraversal.StrongSnake