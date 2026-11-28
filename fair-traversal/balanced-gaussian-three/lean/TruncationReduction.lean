import Mathlib

/- Source component: BasicReduction.lean -/


namespace GillibertFairTraversal
open SimpleGraph

/-- The exact fair-multiset property in the catalogue, separated from its open assertion. -/
def Fair {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ (r k : ℕ), 0 < r ∧ 0 < k ∧
    ∃ (a b : Fin r → V) (P : ∀ i, G.Walk (a i) (b i)),
      (∀ i, (P i).IsHamiltonian) ∧
      ∀ e ∈ G.edgeSet, (Finset.univ.filter fun i => e ∈ (P i).edges).card = k

/-- Partial result only: fairness supplies a Hamiltonian path. -/
theorem fair_implies_hasHamiltonianPath {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h : Fair G) :
    ∃ (a b : V) (P : G.Walk a b), P.IsHamiltonian := by
  obtain ⟨r, k, hr, _, a, b, P, hP, _⟩ := h
  exact ⟨a ⟨0, hr⟩, b ⟨0, hr⟩, P ⟨0, hr⟩, hP ⟨0, hr⟩⟩

#print axioms fair_implies_hasHamiltonianPath
end GillibertFairTraversal


/- Source component: TruncationExtraction.lean -/


namespace GillibertFairTraversal

open Finset

variable {I E : Type*} [Fintype I] [Fintype E] [DecidableEq E]

/-- Count a finite incidence relation by rows or by the columns in a chosen edge set. -/
theorem restricted_incidence_total (S : I → Finset E) (F : Finset E) :
    ∑ i : I, (F.filter fun e => e ∈ S i).card =
      ∑ e ∈ F, (Finset.univ.filter fun i : I => e ∈ S i).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]

/-- Uniform coverage forces the expected number of chosen distinguished edges. -/
theorem uniform_restricted_total (S : I → Finset E) (F : Finset E) (k : ℕ)
    (hcover : ∀ e : E, (Finset.univ.filter fun i : I => e ∈ S i).card = k) :
    ∑ i : I, (F.filter fun e => e ∈ S i).card = F.card * k := by
  rw [restricted_incidence_total]
  simp only [hcover, Finset.sum_const, smul_eq_mul]

/-- A fair family of paths on a clique truncation must include a path using fewer
than N external edges. The actual graph-theoretic contraction is a separate step.

Here E is the whole edge type, F the external edges, S i the edge set of path i,
L=Nd-1 its length, and |E|=d|F|. -/
theorem uniform_cover_extract_sparse_member [Nonempty I]
    (S : I → Finset E) (F : Finset E) (d N L k : ℕ)
    (hrow : ∀ i : I, (S i).card = L)
    (hcover : ∀ e : E, (Finset.univ.filter fun i : I => e ∈ S i).card = k)
    (hsize : Fintype.card E = d * F.card)
    (hlength : L + 1 = d * N) :
    ∃ i : I, (F.filter fun e => e ∈ S i).card < N := by
  classical
  have hfull : Fintype.card I * L = Fintype.card E * k := by
    have h := uniform_restricted_total S Finset.univ k hcover
    have heq (i : I) : (Finset.univ.filter fun e : E => e ∈ S i) = S i := by
      ext e
      simp
    simpa only [heq, hrow, Finset.sum_const, Finset.card_univ, smul_eq_mul] using h
  have hpart := uniform_restricted_total S F k hcover
  have hr : 0 < Fintype.card I := Fintype.card_pos
  by_contra! hlarge
  have hsum : Fintype.card I * N ≤ ∑ i : I, (F.filter fun e => e ∈ S i).card := by
    calc
      Fintype.card I * N = ∑ _i : I, N := by simp
      _ ≤ ∑ i : I, (F.filter fun e => e ∈ S i).card := by
        apply Finset.sum_le_sum
        intro i hi
        exact hlarge i
  have heq : d * (∑ i : I, (F.filter fun e => e ∈ S i).card) = Fintype.card I * L := by
    rw [hpart, hfull, hsize]
    ring
  have hmul := Nat.mul_le_mul_left d hsum
  nlinarith

#print axioms restricted_incidence_total
#print axioms uniform_restricted_total
#print axioms uniform_cover_extract_sparse_member

/-- Finset-universe version: edges outside U need not have positive coverage. -/
theorem uniform_cover_extract_sparse_member_finset [Nonempty I]
    (S : I → Finset E) (U F : Finset E) (d N L k : ℕ)
    (hsub : ∀ i : I, S i ⊆ U) (hFU : F ⊆ U)
    (hrow : ∀ i : I, (S i).card = L)
    (hcover : ∀ e ∈ U, (Finset.univ.filter fun i : I => e ∈ S i).card = k)
    (hsize : U.card = d * F.card)
    (hlength : L + 1 = d * N) :
    ∃ i : I, (F.filter fun e => e ∈ S i).card < N := by
  classical
  have htotal (A : Finset E) (hA : A ⊆ U) :
      ∑ i : I, (A.filter fun e => e ∈ S i).card = A.card * k := by
    rw [restricted_incidence_total]
    calc
      ∑ e ∈ A, (Finset.univ.filter fun i : I => e ∈ S i).card = ∑ _e ∈ A, k := by
        apply Finset.sum_congr rfl
        intro e he
        exact hcover e (hA he)
      _ = A.card * k := by simp
  have hfull : Fintype.card I * L = U.card * k := by
    have h := htotal U (Finset.Subset.refl U)
    have heq (i : I) : (U.filter fun e => e ∈ S i) = S i := by
      ext e
      simp only [Finset.mem_filter]
      exact ⟨fun he => he.2, fun he => ⟨hsub i he, he⟩⟩
    simpa only [heq, hrow, Finset.sum_const, Finset.card_univ, smul_eq_mul] using h
  have hpart := htotal F hFU
  have hr : 0 < Fintype.card I := Fintype.card_pos
  by_contra! hlarge
  have hsum : Fintype.card I * N ≤ ∑ i : I, (F.filter fun e => e ∈ S i).card := by
    calc
      Fintype.card I * N = ∑ _i : I, N := by simp
      _ ≤ ∑ i : I, (F.filter fun e => e ∈ S i).card := by
        apply Finset.sum_le_sum
        intro i hi
        exact hlarge i
  have heq : d * (∑ i : I, (F.filter fun e => e ∈ S i).card) = Fintype.card I * L := by
    rw [hpart, hfull, hsize]
    ring
  have hmul := Nat.mul_le_mul_left d hsum
  nlinarith

#print axioms uniform_cover_extract_sparse_member_finset

end GillibertFairTraversal


/- Source component: WalkProjection.lean -/


namespace GillibertFairTraversal
open SimpleGraph

variable {W V : Type*} [DecidableEq V] {G : SimpleGraph W} {H : SimpleGraph V}

/-- Number of edges of a walk which change its projected block. -/
def blockTransitions (f : W → V) : {a b : W} → G.Walk a b → ℕ
  | _, _, .nil => 0
  | _, _, .cons' a v _ _ p =>
      if f a = f v then blockTransitions f p else blockTransitions f p + 1

/-- Contract every edge whose endpoints lie in the same block. -/
def projectedWalk (f : W → V)
    (hmap : ∀ {a b : W}, G.Adj a b → f a = f b ∨ H.Adj (f a) (f b)) :
    {a b : W} → G.Walk a b → H.Walk (f a) (f b)
  | _, _, .nil => .nil
  | _, _, .cons' a v _ hadj p =>
      if heq : f a = f v then (projectedWalk f hmap p).copy heq.symm rfl
      else .cons ((hmap hadj).resolve_left heq) (projectedWalk f hmap p)

theorem projectedWalk_length (f : W → V)
    (hmap : ∀ {a b : W}, G.Adj a b → f a = f b ∨ H.Adj (f a) (f b))
    {a b : W} (p : G.Walk a b) :
    (projectedWalk f hmap p).length = blockTransitions f p := by
  induction p with
  | nil => rfl
  | @cons a v b hadj p ih =>
    simp only [projectedWalk, blockTransitions]
    split <;> simp_all

theorem mem_projectedWalk_support (f : W → V)
    (hmap : ∀ {a b : W}, G.Adj a b → f a = f b ∨ H.Adj (f a) (f b))
    {a b : W} (p : G.Walk a b) (y : V) :
    y ∈ (projectedWalk f hmap p).support ↔ ∃ x ∈ p.support, f x = y := by
  induction p with
  | nil => simp [projectedWalk, eq_comm]
  | @cons a v b hadj p ih =>
    simp only [projectedWalk]
    split
    · rename_i heq
      rw [Walk.support_copy, ih]
      simp only [Walk.support_cons, List.mem_cons]
      constructor
      · rintro ⟨x, hx, hxy⟩
        exact ⟨x, Or.inr hx, hxy⟩
      · rintro ⟨x, hx | hx, hxy⟩
        · subst x
          exact ⟨v, p.start_mem_support, heq.symm.trans hxy⟩
        · exact ⟨x, hx, hxy⟩
    · simp only [Walk.support_cons, List.mem_cons, ih]
      aesop

/-- A surjective projection of a Hamiltonian walk with fewer than |V| block
transitions contracts to a Hamiltonian path on V. -/
theorem projectedWalk_isHamiltonian [Fintype V] [DecidableEq W]
    (f : W → V) (hsurj : Function.Surjective f)
    (hmap : ∀ {a b : W}, G.Adj a b → f a = f b ∨ H.Adj (f a) (f b))
    {a b : W} (p : G.Walk a b) (hp : p.IsHamiltonian)
    (htrans : blockTransitions f p < Fintype.card V) :
    (projectedWalk f hmap p).IsHamiltonian := by
  let q := projectedWalk f hmap p
  have hmem (y : V) : y ∈ q.support := by
    obtain ⟨x, rfl⟩ := hsurj y
    exact (mem_projectedWalk_support f hmap p (f x)).mpr ⟨x, hp.mem_support x, rfl⟩
  have hget : Function.Surjective q.support.get := by
    intro y
    exact List.mem_iff_get.mp (hmem y)
  have hle : Fintype.card (Fin q.support.length) ≤ Fintype.card V := by
    simp only [Fintype.card_fin, Walk.length_support]
    have hl := projectedWalk_length f hmap p
    dsimp [q] at *
    omega
  have hge := Fintype.card_le_of_surjective q.support.get hget
  have heq := Nat.le_antisymm hle hge
  apply Walk.isHamiltonian_iff_support_get_bijective.mpr
  exact ⟨hget.injective_of_finite (Fintype.equivOfCardEq heq), hget⟩

/-- An unordered edge crosses blocks exactly when its projected pair is not diagonal. -/
def crossesBlocks (f : W → V) (e : Sym2 W) : Prop := ¬ (e.map f).IsDiag

instance (f : W → V) (e : Sym2 W) : Decidable (crossesBlocks f e) := by
  unfold crossesBlocks
  infer_instance

theorem blockTransitions_eq_filtered_length (f : W → V) {a b : W} (p : G.Walk a b) :
    blockTransitions f p = (p.edges.filter fun e => crossesBlocks f e).length := by
  induction p with
  | nil => simp [blockTransitions]
  | @cons a v b hadj p ih =>
    simp only [blockTransitions, Walk.edges_cons]
    by_cases h : f a = f v
    · simp [h, crossesBlocks, ih]
    · simp [h, crossesBlocks, ih]

theorem blockTransitions_eq_filtered_card [DecidableEq W]
    (f : W → V) {a b : W} (p : G.Walk a b) (hp : p.IsTrail) :
    blockTransitions f p = (p.edges.toFinset.filter fun e => crossesBlocks f e).card := by
  rw [blockTransitions_eq_filtered_length]
  rw [List.filter_toFinset]
  exact (List.toFinset_card_of_nodup (hp.edges_nodup.filter _)).symm

#print axioms projectedWalk_length
#print axioms mem_projectedWalk_support
#print axioms projectedWalk_isHamiltonian
#print axioms blockTransitions_eq_filtered_card
end GillibertFairTraversal


/- Source component: CliqueTruncationBasics.lean -/


namespace GillibertFairTraversal
open SimpleGraph Finset

variable {V : Type*}

/-- Replace every vertex by the clique on its outgoing darts. -/
def cliqueTruncation (H : SimpleGraph V) : SimpleGraph H.Dart where
  Adj a b := (a.fst = b.fst ∧ a ≠ b) ∨ b = a.symm
  symm := ⟨by
    intro a b hab
    rcases hab with ⟨h,hn⟩ | h
    · exact Or.inl ⟨h.symm,hn.symm⟩
    · right
      subst b
      simp⟩
  loopless := ⟨by
    intro a h
    rcases h with ⟨_,hn⟩ | h
    · exact hn rfl
    · exact a.symm_ne h.symm⟩

/-- The edges reconnecting the two opposite darts of a base edge. -/
def externalMatching (H : SimpleGraph V) : SimpleGraph H.Dart where
  Adj a b := b = a.symm
  symm := ⟨by
    intro a b h
    subst b
    simp⟩
  loopless := ⟨by
    intro a h
    exact a.symm_ne h.symm⟩

instance (H : SimpleGraph V) [DecidableEq V] : DecidableRel (cliqueTruncation H).Adj := by
  intro a b
  change Decidable ((a.fst = b.fst ∧ a ≠ b) ∨ b = a.symm)
  infer_instance

instance (H : SimpleGraph V) [DecidableEq V] : DecidableRel (externalMatching H).Adj := by
  intro a b
  change Decidable (b = a.symm)
  infer_instance

def dartFiberEquiv (H : SimpleGraph V) (v : V) :
    {a : H.Dart // a.fst = v} ≃ H.neighborSet v where
  toFun a := ⟨a.val.snd, by
    change H.Adj v a.val.snd
    simpa only [a.prop] using a.val.adj⟩
  invFun w := ⟨⟨(v,w.val),w.prop⟩,rfl⟩
  left_inv := by
    intro a
    apply Subtype.ext
    apply Dart.ext
    apply Prod.ext
    · exact a.prop.symm
    · rfl
  right_inv := by intro w; rfl

theorem cliqueTruncation_projection (H : SimpleGraph V) {a b : H.Dart}
    (hab : (cliqueTruncation H).Adj a b) :
    a.fst = b.fst ∨ H.Adj a.fst b.fst := by
  rcases hab with ⟨h,_⟩ | h
  · exact Or.inl h
  · subst b
    exact Or.inr a.adj

theorem externalMatching_degree [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (a : H.Dart) :
    (externalMatching H).degree a = 1 := by
  have h : (externalMatching H).neighborFinset a = {a.symm} := by
    ext b
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    rfl
  rw [← SimpleGraph.card_neighborFinset_eq_degree, h]
  simp

theorem cliqueTruncation_degree [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (d : ℕ)
    (hreg : ∀ v : V, H.degree v = d) (a : H.Dart) :
    (cliqueTruncation H).degree a = d := by
  classical
  let F : Finset H.Dart := Finset.univ.filter fun b => b.fst = a.fst
  have hF : F.card = d := by
    calc
      F.card = Fintype.card {b : H.Dart // b.fst = a.fst} := by
        simp [F, Fintype.card_subtype]
      _ = Fintype.card (H.neighborSet a.fst) := Fintype.card_congr (dartFiberEquiv H a.fst)
      _ = H.degree a.fst := SimpleGraph.card_neighborSet_eq_degree H a.fst
      _ = d := hreg _
  have ha : a ∈ F := by simp [F]
  have hsymm : a.symm ∉ F := by simp [F, Dart.symm, a.snd_ne_fst]
  have hset : (cliqueTruncation H).neighborFinset a = insert a.symm (F.erase a) := by
    ext b
    rw [SimpleGraph.mem_neighborFinset]
    change ((a.fst = b.fst ∧ a ≠ b) ∨ b = a.symm) ↔ _
    simp only [Finset.mem_insert,
      Finset.mem_erase, F, Finset.mem_filter, Finset.mem_univ, true_and]
    aesop
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hset]
  rw [Finset.card_insert_of_notMem (fun h => hsymm (Finset.mem_of_mem_erase h))]
  rw [Finset.card_erase_of_mem ha, hF]
  have hd : 0 < d := by
    rw [← hF]
    exact Finset.card_pos.mpr ⟨a,ha⟩
  omega

#print axioms cliqueTruncation_projection
#print axioms externalMatching_degree
#print axioms cliqueTruncation_degree

theorem cliqueTruncation_card_vertices [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (d : ℕ)
    (hreg : ∀ v : V, H.degree v = d) :
    Fintype.card H.Dart = d * Fintype.card V := by
  rw [H.dart_card_eq_sum_degrees]
  simp [hreg, Nat.mul_comm]

theorem cliqueTruncation_card_edges [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (d : ℕ)
    (hreg : ∀ v : V, H.degree v = d) :
    (cliqueTruncation H).edgeFinset.card = d *
      ((cliqueTruncation H).edgeFinset.filter fun e => ¬ (e.map (fun a : H.Dart => a.fst)).IsDiag).card := by
  classical
  have hext : ((cliqueTruncation H).edgeFinset.filter fun e => ¬ (e.map (fun a : H.Dart => a.fst)).IsDiag) =
      (externalMatching H).edgeFinset := by
    ext e
    refine Sym2.ind (fun a b => ?_) e
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    change (((a.fst = b.fst ∧ a ≠ b) ∨ b = a.symm) ∧ ¬ a.fst = b.fst) ↔ b = a.symm
    constructor
    · rintro ⟨h,hn⟩
      rcases h with ⟨heq,_⟩ | heq
      · exact (hn heq).elim
      · exact heq
    · intro h
      refine ⟨Or.inr h, ?_⟩
      subst b
      exact a.fst_ne_snd
  rw [hext]
  have ht := (cliqueTruncation H).sum_degrees_eq_twice_card_edges
  simp only [cliqueTruncation_degree H d hreg, Finset.sum_const,
    Finset.card_univ, smul_eq_mul] at ht
  have hm := (externalMatching H).sum_degrees_eq_twice_card_edges
  simp only [externalMatching_degree, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, Nat.mul_one] at hm
  rw [hm] at ht
  nlinarith

theorem cliqueTruncation_fst_surjective [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (d : ℕ) (hd : 0 < d)
    (hreg : ∀ v : V, H.degree v = d) :
    Function.Surjective (fun a : H.Dart => a.fst) := by
  intro v
  have hpos : 0 < (H.neighborFinset v).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg]
    exact hd
  obtain ⟨w,hw⟩ := Finset.card_pos.mp hpos
  exact ⟨⟨(v,w), (SimpleGraph.mem_neighborFinset H v w).mp hw⟩, rfl⟩

#print axioms cliqueTruncation_card_vertices
#print axioms cliqueTruncation_card_edges
#print axioms cliqueTruncation_fst_surjective
end GillibertFairTraversal


/- Source component: ReductionConclusion.txt -/
namespace GillibertFairTraversal
open SimpleGraph

/-- General block-projection obstruction to fairness. It applies to clique
truncations once their two cardinality identities are established.

This is an actual SimpleGraph.Walk conclusion, not just an incidence certificate.
The cardinality identities and projection hypotheses are explicit assumptions. -/
theorem fair_projection_hasHamiltonianPath
    {W V : Type} [Fintype W] [Fintype V] [DecidableEq W] [DecidableEq V]
    (G : SimpleGraph W) [Fintype G.edgeSet] (H : SimpleGraph V)
    (f : W → V) (hsurj : Function.Surjective f)
    (hmap : ∀ {a b : W}, G.Adj a b → f a = f b ∨ H.Adj (f a) (f b))
    (d : ℕ) (hvertices : Fintype.card W = d * Fintype.card V)
    (hedges : G.edgeFinset.card =
      d * (G.edgeFinset.filter fun e => crossesBlocks f e).card)
    (hfair : Fair G) :
    ∃ a b : V, ∃ p : H.Walk a b, p.IsHamiltonian := by
  classical
  obtain ⟨r,k,hr,_hk,a,b,P,hP,hcover⟩ := hfair
  let i0 : Fin r := ⟨0,hr⟩
  letI : Nonempty (Fin r) := ⟨i0⟩
  have hW : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨a i0⟩
  let S : Fin r → Finset (Sym2 W) := fun i => (P i).edges.toFinset
  let U := G.edgeFinset
  let F := U.filter fun e => crossesBlocks f e
  have hsub (i : Fin r) : S i ⊆ U := by
    intro e he
    exact SimpleGraph.mem_edgeFinset.mpr ((P i).edges_subset_edgeSet (List.mem_toFinset.mp he))
  have hrow (i : Fin r) : (S i).card = Fintype.card W - 1 := by
    calc
      (S i).card = (P i).edges.length :=
        List.toFinset_card_of_nodup (hP i).isPath.isTrail.edges_nodup
      _ = (P i).length := (P i).length_edges
      _ = Fintype.card W - 1 := (hP i).length_eq
  have hcov (e : Sym2 W) (he : e ∈ U) :
      (Finset.univ.filter fun i : Fin r => e ∈ S i).card = k := by
    simpa only [S, List.mem_toFinset] using
      hcover e (SimpleGraph.mem_edgeFinset.mp he)
  have hlen : (Fintype.card W - 1) + 1 = d * Fintype.card V := by
    rw [Nat.sub_add_cancel hW]
    exact hvertices
  obtain ⟨i,hi⟩ := uniform_cover_extract_sparse_member_finset
    S U F d (Fintype.card V) (Fintype.card W - 1) k
    hsub (Finset.filter_subset _ _) hrow hcov hedges hlen
  have hfilter : (F.filter fun e => e ∈ S i) =
      ((P i).edges.toFinset.filter fun e => crossesBlocks f e) := by
    ext e
    simp only [F, S, Finset.mem_filter]
    constructor
    · rintro ⟨⟨_,hcross⟩,hp⟩
      exact ⟨hp,hcross⟩
    · rintro ⟨hp,hcross⟩
      exact ⟨⟨hsub i hp,hcross⟩,hp⟩
  rw [hfilter] at hi
  have ht : blockTransitions f (P i) < Fintype.card V := by
    rw [blockTransitions_eq_filtered_card f (P i) (hP i).isPath.isTrail]
    exact hi
  exact ⟨f (a i),f (b i),projectedWalk f hmap (P i),
    projectedWalk_isHamiltonian f hsurj hmap (P i) (hP i) ht⟩

#print axioms fair_projection_hasHamiltonianPath
end GillibertFairTraversal


/- Source component: CliqueTruncationConclusion.txt -/
namespace GillibertFairTraversal
open SimpleGraph

/-- Necessary direction of the clique-truncation characterization, proved for
every finite positive-degree regular base graph, without symmetry hypotheses.
This does not assert the open Fair Traversal conjecture. -/
theorem fair_cliqueTruncation_implies_hasHamiltonianPath
    {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (d : ℕ) (hd : 0 < d)
    (hreg : ∀ v : V, H.degree v = d)
    (hfair : Fair (cliqueTruncation H)) :
    ∃ a b : V, ∃ p : H.Walk a b, p.IsHamiltonian := by
  classical
  apply fair_projection_hasHamiltonianPath (cliqueTruncation H) H (fun a : H.Dart => a.fst)
    (cliqueTruncation_fst_surjective H d hd hreg)
    (fun h => cliqueTruncation_projection H h)
    d (cliqueTruncation_card_vertices H d hreg)
    (cliqueTruncation_card_edges H d hreg)
  exact hfair

#print axioms fair_cliqueTruncation_implies_hasHamiltonianPath
end GillibertFairTraversal


