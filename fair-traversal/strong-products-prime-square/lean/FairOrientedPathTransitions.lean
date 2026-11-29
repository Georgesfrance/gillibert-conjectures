import FairRegularPathSequences
import FairPermutationFamilyMix

namespace GillibertFairTraversal.PathSequences
open SimpleGraph PermutationBundle
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
variable (P : Family G d)
abbrev Idx := Bool × Fin P.r
def start (i : Idx P) := if i.1 then P.b i.2 else P.a i.2
def finish (i : Idx P) := if i.1 then P.a i.2 else P.b i.2
def path (i : Idx P) : G.Walk (start P i) (finish P i) := by
  rcases i with ⟨f,i⟩
  cases f
  · exact P.path i
  · exact (P.path i).reverse

theorem start_count (v : V) : (∑ i : Idx P, if v=start P i then 1 else 0)=P.t := by
  simpa only [Idx,Fintype.sum_prod_type,Fintype.sum_bool,start,if_true,if_false,
    Bool.false_eq_true,Finset.sum_add_distrib,add_comm] using P.ends v

theorem finish_count (v : V) : (∑ i : Idx P, if v=finish P i then 1 else 0)=P.t := by
  simpa only [Idx,Fintype.sum_prod_type,Fintype.sum_bool,finish,if_true,if_false,
    Bool.false_eq_true,Finset.sum_add_distrib,add_comm] using P.ends v

def allowed (i j : Idx P) : Prop := G.Adj (finish P i) (start P j)
instance : DecidableRel (allowed P) := fun i j => inferInstanceAs (Decidable (G.Adj _ _))

private theorem sum_by_endpoint {J : Type} [Fintype J] (f : J → V) (t : ℕ)
    (count : ∀ v,(∑ i : J,if v=f i then 1 else 0)=t) (g : V → ℕ) :
    (∑ i : J,g (f i))=∑ v : V,t*g v := by
  calc
    _ = ∑ i : J, ∑ v : V,(if v=f i then 1 else 0)*g v := by simp
    _ = _ := by rw [Finset.sum_comm]; simp only [←Finset.sum_mul,count]

private theorem neighbor_count (reg : ∀ x,G.degree x=d) (v : V) :
    (∑ x : V,if G.Adj v x then 1 else 0)=d := by
  rw [←reg v,SimpleGraph.degree,Finset.card_eq_sum_ones]
  simp only [SimpleGraph.neighborFinset_eq_filter,Finset.sum_filter]

theorem out_count (reg : ∀ x,G.degree x=d) (i : Idx P) :
    (∑ j : Idx P,if allowed P i j then 1 else 0)=d*P.t := by
  change (∑ j : Idx P, if G.Adj (finish P i) (start P j) then 1 else 0)=_
  rw [sum_by_endpoint (start P) P.t (start_count P) (fun v => if G.Adj (finish P i) v then 1 else 0)]
  rw [← Finset.mul_sum,neighbor_count reg,Nat.mul_comm]

theorem in_count (reg : ∀ x,G.degree x=d) (j : Idx P) :
    (∑ i : Idx P,if allowed P i j then 1 else 0)=d*P.t := by
  change (∑ i : Idx P,if G.Adj (finish P i) (start P j) then 1 else 0)=_
  simp only [G.adj_comm (finish P _) (start P j)]
  rw [sum_by_endpoint (finish P) P.t (finish_count P) (fun v => if G.Adj (start P j) v then 1 else 0)]
  rw [← Finset.mul_sum,neighbor_count reg,Nat.mul_comm]

def gapUse (x y : V) (i j : Idx P) : ℕ := if s(finish P i,start P j)=s(x,y) then 1 else 0

theorem gap_count {x y : V} (hxy : G.Adj x y) :
    (∑ j : Idx P, ∑ i : Idx P,if allowed P i j then gapUse P x y i j else 0)=2*P.t^2 := by
  let F := fun (u v : V) => if G.Adj u v then (if s(u,v)=s(x,y) then 1 else 0 : ℕ) else 0
  change (∑ j : Idx P,∑ i : Idx P,F (finish P i) (start P j))=_
  have inner (j : Idx P) : (∑ i : Idx P,F (finish P i) (start P j)) = ∑ u : V,P.t*F u (start P j) :=
    sum_by_endpoint (finish P) P.t (finish_count P) (fun u => F u (start P j))
  simp_rw [inner]
  rw [sum_by_endpoint (start P) P.t (start_count P) (fun v => ∑ u : V,P.t*F u v)]
  have factor (u v : V) : F u v = (if x=u then 1 else 0)*(if y=v then 1 else 0)+
      (if y=u then 1 else 0)*(if x=v then 1 else 0) := by
    dsimp [F]
    simp only [Sym2.eq_iff]
    have ne := hxy.ne
    by_cases hx : x=u <;> by_cases hy : y=v <;> by_cases hx' : y=u <;> by_cases hy' : x=v <;>
      simp_all [eq_comm,G.adj_comm]
  simp_rw [factor,←Finset.mul_sum,Finset.sum_add_distrib,←Finset.sum_mul]
  simp
  ring

theorem projected_edge_total (reg : ∀ z,G.degree z=d) {x y : V} (hxy : G.Adj x y) (n : ℕ) :
    total (allowed P) (fun i => (path P i).edges.count s(x,y)) (gapUse P x y) (n+1) =
      (n+2)*(d*P.t)^(n+1)*(2*P.k)+(n+1)*(d*P.t)^n*(2*P.t^2) := by
  apply total_exact _ _ _ _ (in_count P reg) (out_count P reg) _ _ _ (gap_count P hxy)
  have count := P.edges s(x,y) hxy
  have hf (i : Fin P.r) : (path P (false,i)).edges=(P.path i).edges := rfl
  have ht (i : Fin P.r) : (path P (true,i)).edges=(P.path i).edges.reverse := (P.path i).edges_reverse
  change (∑ z : Bool × Fin P.r,(path P z).edges.count s(x,y))=_
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [hf,ht,List.count_reverse,count,two_mul]

#print axioms projected_edge_total
#print axioms in_count
#print axioms out_count
#print axioms gap_count
end GillibertFairTraversal.PathSequences
