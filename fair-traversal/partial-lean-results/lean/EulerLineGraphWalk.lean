import Mathlib

namespace GillibertFairTraversal.LineGraphEuler
open SimpleGraph
variable {V : Type} [DecidableEq V] {B : SimpleGraph V}

private theorem chain_and {α : Type*} {R S : α → α → Prop} (l : List α) :
    l.IsChain R → l.IsChain S → l.IsChain (fun a b => R a b ∧ S a b) := by
  induction l using List.twoStepInduction with
  | nil => simp
  | singleton a => simp
  | cons_cons a b l _ ih =>
    simp only [List.isChain_cons_cons]
    rintro ⟨h,hs⟩ ⟨k,ks⟩
    exact ⟨⟨h,k⟩,ih b hs ks⟩

/-- The actual base-edge vertices in the order in which a walk visits them. -/
def edgeSupport {a b : V} (p : B.Walk a b) : List B.edgeSet :=
  p.edges.attach.map fun e => ⟨e.val,p.edges_subset_edgeSet e.property⟩

def edgeOfAdj {a b : V} (h : B.Adj a b) : B.edgeSet := ⟨s(a,b),h⟩

@[simp] theorem edgeSupport_nil (a : V) : edgeSupport (B := B) (Walk.nil : B.Walk a a) = [] := rfl

theorem edgeSupport_map_val {a b : V} (p : B.Walk a b) :
    (edgeSupport p).map Subtype.val = p.edges := by
  simp [edgeSupport, List.map_map]

@[simp] theorem edgeSupport_cons {a v b : V} (h : B.Adj a v) (p : B.Walk v b) :
    edgeSupport (Walk.cons h p) = edgeOfAdj h :: edgeSupport p := by
  simp [edgeSupport,edgeOfAdj]

theorem edgeSupport_nodup {a b : V} (p : B.Walk a b) (hp : p.IsTrail) :
    (edgeSupport p).Nodup := by
  apply List.Nodup.of_map (f := Subtype.val)
  rw [edgeSupport_map_val]
  exact hp.edges_nodup

theorem edgeSupport_mem {a b : V} (p : B.Walk a b) (hp : p.IsEulerian) (e : B.edgeSet) :
    e ∈ edgeSupport p := by
  have he : e.val ∈ (edgeSupport p).map Subtype.val := by
    rw [edgeSupport_map_val]
    exact hp.mem_edges_iff.mpr e.property
  obtain ⟨f,hf,heq⟩ := List.mem_map.mp he
  exact (Subtype.ext heq) ▸ hf

theorem edges_shared_chain {a b : V} (p : B.Walk a b) :
    p.edges.IsChain (fun e f => ∃ v : V, v ∈ e ∧ v ∈ f) := by
  induction p with
  | nil => simp
  | @cons a v b h p ih =>
    cases p with
    | nil => simp
    | @cons v w b hv p =>
      simp only [Walk.edges_cons, List.isChain_cons_cons] at ih ⊢
      exact ⟨⟨v,by simp,by simp⟩,ih⟩

theorem edgeSupport_chain {a b : V} (p : B.Walk a b) (hp : p.IsTrail) :
    (edgeSupport p).IsChain B.lineGraph.Adj := by
  have hne : p.edges.IsChain (fun e f => e ≠ f) := hp.edges_nodup.isChain
  have hshared := edges_shared_chain p
  have hc : p.edges.IsChain (fun e f => e ≠ f ∧ ∃ v : V, v ∈ e ∧ v ∈ f) :=
    chain_and _ hne hshared
  rw [← edgeSupport_map_val p] at hc
  have hmap := (List.isChain_map Subtype.val).mp hc
  apply hmap.imp
  intro e f h
  exact B.lineGraph_adj_iff_exists.mpr ⟨fun heq => h.1 (congrArg Subtype.val heq),h.2⟩

theorem edgeSupport_ne_nil {a b : V} (p : B.Walk a b) (hpos : 0 < p.length) :
    edgeSupport p ≠ [] := by
  intro h
  have he := congrArg List.length (edgeSupport_map_val p)
  rw [h] at he
  simp only [List.map_nil, List.length_nil, Walk.length_edges] at he
  omega

/-- A nonempty actual Eulerian base walk gives a genuine Hamiltonian walk
of its line graph, with the prescribed base-edge support order. -/
theorem eulerian_has_hamiltonian_line_walk {a b : V}
    (p : B.Walk a b) (hp : p.IsEulerian) (hpos : 0 < p.length) :
    ∃ e f : B.edgeSet, ∃ q : B.lineGraph.Walk e f,
      q.IsHamiltonian ∧ q.support = edgeSupport p := by
  let q := Walk.ofSupport (edgeSupport p) (edgeSupport_ne_nil p hpos)
    (edgeSupport_chain p hp.isTrail)
  have hsupport : q.support = edgeSupport p := Walk.support_ofSupport _ _
  refine ⟨_,_,q,?_,hsupport⟩
  apply Walk.IsPath.isHamiltonian_of_mem
  · rw [Walk.isPath_def,hsupport]
    exact edgeSupport_nodup p hp.isTrail
  · intro e
    rw [hsupport]
    exact edgeSupport_mem p hp e

#print axioms eulerian_has_hamiltonian_line_walk
end GillibertFairTraversal.LineGraphEuler
