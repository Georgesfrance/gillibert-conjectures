import TruncationHighChosenPorts
import TruncationHighIndexOrder

/-! Verified derivation of HIGH block links from the actual base path's
chosen ports and the explicit ordering equivalence. No link hypothesis
is supplied: the four cases are the singleton, reversed prefix, chord,
and forward suffix. -/

namespace GillibertFairTraversal.TruncationHighRouteLinks

open SimpleGraph HamiltonianPathPorts HamiltonianChordIndex
open TruncationHighChosenPorts TruncationHighIndexOrder

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj]

def routeFirst {a b : V} (p : H.Walk a b) (j : Fin (p.length+1))
    (hj2 : 2 ≤ j.val) (hj : j.val < p.length)
    (hau : H.Adj (p.getVert 0) (p.getVert j.val))
    (k : Fin (p.length+2)) : H.Dart :=
  match highIndex j.isLt k with
  | none => singletonDart H p j (by omega)
  | some i => entryDart H p j hj hau i

def routeLast {a b : V} (p : H.Walk a b) (j : Fin (p.length+1))
    (hj2 : 2 ≤ j.val) (hj : j.val < p.length)
    (hau : H.Adj (p.getVert 0) (p.getVert j.val))
    (k : Fin (p.length+2)) : H.Dart :=
  match highIndex j.isLt k with
  | none => singletonDart H p j (by omega)
  | some i => if hi : i.val < p.length then exitDart H p j hau i hi
      else entryDart H p j hj hau i

omit [Fintype V] [DecidableRel H.Adj] in
private theorem entry_before {a b : V} (p : H.Walk a b)
    (j : Fin (p.length+1)) (hj : j.val < p.length)
    (hau : H.Adj (p.getVert 0) (p.getVert j.val))
    (i : Fin (p.length+1)) (hi : i.val < j.val) :
    entryDart H p j hj hau i = outgoing H p ⟨i.val,by omega⟩ := by
  unfold entryDart
  split_ifs with hz he
  · rfl
  · have hv := congrArg Fin.val he
    omega
  · rfl

omit [Fintype V] [DecidableEq V] [DecidableRel H.Adj] in
private theorem entry_after {a b : V} (p : H.Walk a b)
    (j : Fin (p.length+1)) (hj : j.val < p.length)
    (hau : H.Adj (p.getVert 0) (p.getVert j.val))
    (i : Fin (p.length+1)) (hi : j.val < i.val) :
    entryDart H p j hj hau i = incoming H p i (by omega) := by
  have hz : i.val ≠ 0 := by omega
  have he : i ≠ j := by intro h; have := congrArg Fin.val h; omega
  have hl : ¬ i.val < j.val := by omega
  simp only [entryDart,dif_neg hz,dif_neg he,dif_neg hl]

omit [Fintype V] [DecidableRel H.Adj] in
/-- Every consecutive pair of chosen HIGH blocks joins by reversal of
the actual base edge. The terminal block's arbitrary last port is never
used as a joining port. -/
theorem route_links {a b : V} (p : H.Walk a b)
    (j : Fin (p.length+1)) (hj2 : 2 ≤ j.val) (hj : j.val < p.length)
    (hau : H.Adj (p.getVert 0) (p.getVert j.val))
    (k : Fin (p.length+1)) :
    (routeLast H p j hj2 hj hau ⟨k.val,by have := k.isLt; omega⟩).symm =
      routeFirst H p j hj2 hj hau ⟨k.val+1,Nat.succ_lt_succ k.isLt⟩ := by
  have hjzero : j.val ≠ 0 := by omega
  have hjzero' : j ≠ 0 := by intro he; exact hjzero (congrArg Fin.val he)
  have hkbound := k.isLt
  by_cases hz : k.val = 0
  · have hnext : 1 ≤ j.val := by omega
    have hidx : j.val-1 < j.val := by omega
    have hzeroLabel : highIndex j.isLt (⟨k.val,by omega⟩ : Fin (p.length+2)) = none := by
      simp [highIndex,hz]
    have hnextLabel : highIndex j.isLt
        (⟨k.val+1,Nat.succ_lt_succ k.isLt⟩ : Fin (p.length+2)) =
        some (⟨j.val-1,by omega⟩ : Fin (p.length+1)) := by
      simp [highIndex,hz,hnext]
    simp only [routeLast,routeFirst,hzeroLabel,hnextLabel]
    rw [entry_before H p j hj hau _ hidx,singletonDart_eq_incoming]
    simp only [incoming,Dart.symm_symm]
  · by_cases hleft : k.val < j.val
    · have hkle : k.val ≤ j.val := by omega
      have hnext : k.val+1 ≤ j.val := by omega
      have hnz : k.val+1 ≠ 0 := by omega
      have hcurpos : 0 < j.val-k.val := by omega
      have hcurlt : j.val-k.val < j.val := by omega
      have hcurlen : j.val-k.val < p.length := by omega
      have hnextlt : j.val-(k.val+1) < j.val := by omega
      simp only [routeLast,routeFirst,highIndex,dif_neg hz,dif_pos hkle,
        dif_neg hnz,dif_pos hnext,dif_pos hcurlen]
      rw [entry_before H p j hj hau _ hnextlt]
      have hcp : j.val-k.val ≠ 0 := by omega
      simp only [exitDart,dif_neg hcp,dif_pos hcurlt,incoming,Dart.symm_symm]
      congr 1
    · by_cases hpivot : k.val = j.val
      · have hkle : k.val ≤ j.val := by omega
        have hnz : k.val+1 ≠ 0 := by omega
        have hnext : ¬ k.val+1 ≤ j.val := by omega
        have hcurLabel : highIndex j.isLt (⟨k.val,by omega⟩ : Fin (p.length+2)) =
            some (⟨0,by omega⟩ : Fin (p.length+1)) := by
          simp [highIndex,hpivot,hjzero']
        have hnextLabel : highIndex j.isLt
            (⟨k.val+1,Nat.succ_lt_succ k.isLt⟩ : Fin (p.length+2)) = some j := by
          simp [highIndex,hpivot]
        simp only [routeLast,routeFirst,hcurLabel,hnextLabel]
        have hlen : 0 < p.length := by omega
        simp [hlen,exitDart,entryDart,hjzero']
      · have hkle : ¬ k.val ≤ j.val := by omega
        have hnz : k.val+1 ≠ 0 := by omega
        have hnext : ¬ k.val+1 ≤ j.val := by omega
        have hc : k.val-1 < p.length := by omega
        have hcp : k.val-1 ≠ 0 := by omega
        have hcl : ¬ k.val-1 < j.val := by omega
        have hna : j.val < k.val := by omega
        simp only [routeLast,routeFirst,highIndex,dif_neg hz,dif_neg hkle,
          dif_neg hnz,dif_neg hnext,dif_pos hc,Nat.add_sub_cancel]
        rw [entry_after H p j hj hau _ hna]
        simp only [exitDart,dif_neg hcp,dif_neg hcl,incoming]

end GillibertFairTraversal.TruncationHighRouteLinks

#print axioms GillibertFairTraversal.TruncationHighRouteLinks.route_links
