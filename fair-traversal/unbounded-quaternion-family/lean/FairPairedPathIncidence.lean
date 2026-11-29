import FairPairedUniformEdgeCount
import FairPairedSplitTranslations

namespace GillibertFairTraversal.MatchingWord
variable {V C : Type} [DecidableEq V]

/-- Membership of an undirected edge in the list of consecutive vertices. -/
def containsEdge (x y : V) : List V → Bool
  | u::v::rest => decide ((x=u ∧ y=v) ∨ (x=v ∧ y=u)) || containsEdge x y (v::rest)
  | _ => false

private theorem endpoints_mem (x y : V) (vs : List V) (he : containsEdge x y vs = true) :
    x ∈ vs ∧ y ∈ vs := by
  match vs with
  | [] | [_] => simp [containsEdge] at he
  | u::v::rest =>
    simp only [containsEdge,Bool.or_eq_true,decide_eq_true_eq] at he
    rcases he with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|ht
    · simp
    · simp
    · have h := endpoints_mem x y (v::rest) ht
      exact ⟨List.mem_cons_of_mem _ h.1,List.mem_cons_of_mem _ h.2⟩

theorem hits_indicator (f : V → C → V) (x y : V) (w : List C) (s : V)
    (hn : (w.scanl f s).Nodup) :
    hits f x y w s = (if containsEdge x y (w.scanl f s) then 1 else 0) := by
  induction w generalizing s with
  | nil => rfl
  | cons c cs ih =>
    let t := f s c
    rw [List.scanl_cons] at hn
    have no : s ∉ cs.scanl f t := (List.nodup_cons.mp hn).1
    have tail := ih t (List.nodup_cons.mp hn).2
    have next : containsEdge x y ((c::cs).scanl f s) =
        (decide ((x=s ∧ y=t) ∨ (x=t ∧ y=s)) || containsEdge x y (cs.scanl f t)) := by
      cases cs <;> simp only [List.scanl_cons,List.scanl_nil] <;> rfl
    rw [next,hits,tail]
    by_cases h : (x=s ∧ y=t) ∨ (x=t ∧ y=s)
    · have absent : containsEdge x y (cs.scanl f t) = false := by
        cases hc : containsEdge x y (cs.scanl f t) with
        | false => rfl
        | true =>
          have ep := endpoints_mem _ _ _ hc
          rcases h with ⟨rfl,_⟩|⟨_,rfl⟩
          · exact (no ep.1).elim
          · exact (no ep.2).elim
      change usesEdge x y s t + _ = _
      simp [usesEdge,h,absent]
    · change usesEdge x y s t + _ = _
      simp [usesEdge,h]

#print axioms hits_indicator

omit [DecidableEq V] in
theorem indexed_seed_replay {n : Nat} (hn : 0<n) (f : V → C → V) (w : List C)
    (len : w.length+1=n) (p : Fin n → V)
    (inj : ∀ i k,p i=p k → i=k) (onto : ∀ v,∃ i,p i=v)
    (edge : ∀ (i : Nat) (hi : i<w.length),
      f (p ⟨i,by omega⟩) w[i] = p ⟨i+1,by omega⟩) :
    (w.scanl f (p ⟨0,hn⟩)).Nodup ∧ ∀ v, v ∈ w.scanl f (p ⟨0,hn⟩) := by
  let vs := w.scanl f (p ⟨0,hn⟩)
  have hlen : vs.length=n := (List.length_scanl).trans len
  have index (i : Nat) (hi : i<n) : vs[i]'(by omega)=p ⟨i,hi⟩ := by
    induction i with
    | zero => exact List.getElem_scanl_zero
    | succ k ih =>
      change (w.scanl f (p ⟨0,hn⟩))[k+1]'(by rw [List.length_scanl,len]; exact hi) = _
      rw [List.getElem_succ_scanl,ih (by omega),edge k (by omega)]
  have eqn : vs=(List.finRange n).map p := by
    apply List.ext_getElem
    · simpa using hlen
    · intro i h₁ h₂
      rw [index i (by omega)]
      simp
  change vs.Nodup ∧ ∀ v, v ∈ vs
  rw [eqn]
  refine ⟨(List.nodup_finRange _).map p (fun _ _ h eq' => h (inj _ _ eq')),?_⟩
  intro v
  obtain ⟨i,hi⟩ := onto v
  exact List.mem_map.mpr ⟨i,List.mem_finRange _,hi⟩

#print axioms indexed_seed_replay
end GillibertFairTraversal.MatchingWord

namespace GillibertFairTraversal.PairedPrimeRouting
open MatchingWord SplitTranslation

private theorem scan_transport {V C : Type} (F : V → V) (f : V → C → V)
    (comm : ∀ x c, F (f x c)=f (F x) c) (s : V) (w : List C) :
    (w.scanl f s).map F = w.scanl f (F s) := by
  induction w generalizing s with
  | nil => rfl
  | cons c cs ih => simp only [List.scanl_cons,List.map_cons,ih,comm]

theorem split_hamilton_replay (m j : Nat) (hm : 0<m) (w : List (Fin 3))
    (s : Physical (2*m)) :
    let f := physicalStep (2*m) j (by omega) false
    (w.scanl f s).Nodup → (∀ v, v ∈ w.scanl f s) → ∀ t,
      (w.scanl f t).Nodup ∧ (∀ v, v ∈ w.scanl f t) := by
  intro f hn hall t
  obtain ⟨F,h0,hi,hs,hc⟩ := split_colour_transitive m j hm s t
  have ht := scan_transport F f hc s w
  rw [h0] at ht
  rw [←ht]
  refine ⟨hn.map F (fun _ _ h eqn => h (hi _ _ eqn)),?_⟩
  intro v
  obtain ⟨u,hu⟩ := hs v
  exact List.mem_map.mpr ⟨u,hall u,hu⟩

#print axioms split_hamilton_replay

private theorem count_pred {A : Type} (l : List A) (p : A → Bool) :
    (l.map (fun z => if p z then 1 else 0)).sum = l.countP p := by
  induction l with
  | nil => rfl
  | cons z zs ih => cases h : p z <;> simp [ih,h,Nat.add_comm]

/-- One Hamiltonian seed per word suffices. The conclusion counts the
starts whose path contains the undirected edge, with the given weights. -/
theorem split_hamilton_family_incidence (m j : Nat) (hm : 0<m)
    (family : List (Nat × List (Fin 3))) (k : Nat)
    (balanced : ∀ a : Fin 3, (family.map (fun z => z.1*z.2.count a)).sum=k) :
    let f := physicalStep (2*m) j (by omega) false
    (∀ z ∈ family, ∃ s, (z.2.scanl f s).Nodup ∧ (∀ v, v ∈ z.2.scanl f s)) →
    (∀ z ∈ family, ∀ s, (z.2.scanl f s).Nodup ∧ (∀ v, v ∈ z.2.scanl f s)) ∧
    (∀ x a, (family.map (fun z => z.1*(physicalStarts m).countP (fun s =>
      containsEdge x (f x a) (z.2.scanl f s)))).sum = 2*k) := by
  intro f seed
  have allH (z) (hz : z ∈ family) : ∀ s, (z.2.scanl f s).Nodup ∧ (∀ v, v ∈ z.2.scanl f s) := by
    obtain ⟨s,hn,hs⟩ := seed z hz
    exact split_hamilton_replay m j hm z.2 s hn hs
  refine ⟨allH,?_⟩
  intro x a
  have counted := split_weighted_uniformity m j hm family k balanced x a
  change (family.map (fun z => z.1*((physicalStarts m).map (hits f x (f x a) z.2)).sum)).sum =
    2*k at counted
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

#print axioms split_hamilton_family_incidence
end GillibertFairTraversal.PairedPrimeRouting
