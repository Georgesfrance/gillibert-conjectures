import FairCyclicVoltageHighLift
import FairCyclicVoltageEnumerationCounts

namespace GillibertFairTraversal.CyclicVoltage
open SimpleGraph

/- Source-only: the base projection of EVERY actual HIGH step is either
a loop at an endpoint or one of the actual consecutive edges of q. -/
def highColumnNat (n k : ℕ) : ℕ :=
  if (k/n)%2=0 then k%n else n-(k%n+1)

theorem highColumnNat_lt (n k : ℕ) (hn : 2 ≤ n) : highColumnNat n k < n := by
  have hh := Nat.mod_lt k (by omega : 0 < n)
  by_cases h : (k/n)%2=0 <;> simp only [highColumnNat,h,if_true,if_false] <;> omega

theorem highColumnNat_progress (n k : ℕ) (hn : 2 ≤ n) :
    highColumnNat n (k+1)=highColumnNat n k ∨
    highColumnNat n (k+1)=highColumnNat n k+1 ∨
    highColumnNat n k=highColumnNat n (k+1)+1 := by
  rcases successor_quotient_remainder k n hn with
    ⟨hinner,hdiv,hmod⟩ | ⟨hlast,hdiv,hmod⟩
  · by_cases h : (k/n)%2=0
    · right; left
      simp only [highColumnNat,hdiv,hmod,h,if_true]
    · right; right
      simp only [highColumnNat,hdiv,hmod,h,if_false]
      omega
  · left
    by_cases h : (k/n)%2=0
    · have h' : (k/n+1)%2≠0 := by omega
      simp only [highColumnNat,hdiv,hmod,h,h',if_true,if_false]
      omega
    · have h' : (k/n+1)%2=0 := by
        have hh := Nat.mod_lt (k/n) (by decide : 0 < 2)
        omega
      simp only [highColumnNat,hdiv,hmod,h,h',if_true,if_false]
      omega

theorem highColumnNat_inside_ne (n k : ℕ) (hn : 2 ≤ n)
    (hinside : k%n+1 < n) : highColumnNat n k ≠ highColumnNat n (k+1) := by
  rcases successor_quotient_remainder k n hn with h | h
  · by_cases heven : (k/n)%2=0 <;>
      simp only [highColumnNat,h.2.1,h.2.2,heven,if_true,if_false] <;> omega
  · omega

theorem highColumnNat_boundary_value (n k : ℕ) (hn : 2 ≤ n)
    (hlast : k%n+1=n) :
    highColumnNat n k=if (k/n)%2=0 then n-1 else 0 := by
  by_cases h : (k/n)%2=0 <;> simp only [highColumnNat,h,if_true,if_false] <;> omega

theorem highColumnNat_boundary_stays (n k : ℕ) (hn : 2 ≤ n)
    (hlast : k%n+1=n) : highColumnNat n (k+1)=highColumnNat n k := by
  rcases successor_quotient_remainder k n hn with h | h
  · omega
  · by_cases heven : (k/n)%2=0
    · have hodd : (k/n+1)%2≠0 := by omega
      simp only [highColumnNat,h.2.1,h.2.2,heven,hodd,if_true,if_false]
      omega
    · have heven' : (k/n+1)%2=0 := by
        have hh := Nat.mod_lt (k/n) (by decide : 0 < 2)
        omega
      simp only [highColumnNat,h.2.1,h.2.2,heven,heven',if_true,if_false]
      omega
theorem highVertexOrder_fst {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {p : ℕ} [NeZero p]
    (α : V → V → ZMod p) {u v : V} (q : H.Walk u v)
    (hq : q.IsHamiltonian) (hn : 2 ≤ q.support.length)
    (k : Fin (p*q.support.length)) :
    (highVertexOrder α q hq k).1=q.getVert (highColumnNat q.support.length k.val) := by
  let n := q.support.length
  have hn0 : 0 < n := by omega
  let r : Fin p := ⟨k.val/n,quotient_lt_of_index_lt k.val p n hn0 k.isLt⟩
  let i : Fin n := ⟨k.val%n,Nat.mod_lt k.val hn0⟩
  have heq : finProdFinEquiv (r,i)=k := by
    apply Fin.ext
    exact Nat.mod_add_div k.val n
  have hv := highVertexOrder_apply α q hq r i
  rw [heq] at hv
  have hf := congrArg Prod.fst hv
  by_cases h : (k.val/q.support.length)%2=0
  · simpa only [r,i,n,h,if_true,highColumnNat] using hf
  · simpa only [r,i,n,h,if_false,highColumnNat,Fin.val_rev] using hf

theorem highLift_external_edge_projects_to_base_path
    {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) (p : ℕ) [NeZero p] (hp : 3 ≤ p)
    (α : V → V → ZMod p)
    (hα : ∀ u v, H.Adj u v → α v u = -α u v)
    {u v : V} (q : H.Walk u v) (hq : q.IsHamiltonian)
    (hn : 2 ≤ q.support.length) (b : H.edgeSet)
    (e : Sym2 (V × ZMod p))
    (he : e∈(highLift H p hp α hα q hq hn).2.2.edges)
    (hproj : e.map Prod.fst=b.val) : b.val∈q.edges := by
  let x := e.out.1
  let y := e.out.2
  have hrepr : s(x,y)=e := e.out_eq
  have he' : s(x,y)∈(highLift H p hp α hα q hq hn).2.2.edges := by
    rw [hrepr]
    exact he
  obtain ⟨k,hk,heq⟩ := (enumerationWalk_mk_mem_edges_iff
    (bundle H p α hα) (Nat.mul_pos (by omega) (by omega))
    (highVertexOrder α q hq) (highVertexOrder_consecutive H p hp α hα q hq hn) x y).mp he'
  have hbase := congrArg (fun z : Sym2 (V × ZMod p) => z.map Prod.fst) heq
  rw [hrepr,hproj] at hbase
  simp only [Sym2.map_mk,highVertexOrder_fst α q hq hn] at hbase
  have hlen : q.support.length=q.length+1 := Walk.length_support q
  rcases highColumnNat_progress q.support.length k hn with hs | hs | hs
  · rw [hs] at hbase
    have hh := b.property
    rw [← hbase] at hh
    have hloop := H.mem_edgeSet.mp hh
    exact (H.loopless.irrefl _ hloop).elim
  · have hrun : highColumnNat q.support.length k < q.length := by
      have hh := highColumnNat_lt q.support.length (k+1) hn
      omega
    rw [← hbase,hs]
    apply (Walk.mk_mem_edges_iff_exists q).mpr
    exact ⟨highColumnNat q.support.length k,hrun,rfl⟩
  · have hrun : highColumnNat q.support.length (k+1) < q.length := by
      have hh := highColumnNat_lt q.support.length k hn
      omega
    rw [← hbase,hs]
    apply (Walk.mk_mem_edges_iff_exists q).mpr
    refine ⟨highColumnNat q.support.length (k+1),hrun,?_⟩
    exact Sym2.eq_swap

#print axioms highColumnNat_progress
#print axioms highVertexOrder_fst
#print axioms highLift_external_edge_projects_to_base_path
end GillibertFairTraversal.CyclicVoltage
