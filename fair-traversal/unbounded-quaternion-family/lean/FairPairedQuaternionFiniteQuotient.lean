import FairPairedQuaternionSplitBaseSeeds

namespace GillibertFairTraversal.QuaternionFiniteQuotient
open PairedPrimeRouting PairedPhysicalLift CyclicLift QuaternionPrimitive

/-- A primitive return on a smaller quotient suffices whenever every prime of
the large fibre already divides the small fibre. The phase can be split or
quaternionic downstairs. -/
theorem lift_seed_of_quotient (D m k j : Nat) (hD : 0<D) (hm : 0<m) (even : m%2=0)
    (div : D ∣ m) (support : m ∣ D^k) (down : Bool)
    (central : (3*(2*m)/2)%(3*(2*D))=(if down then 3*(2*D)/2 else 0)%(3*(2*D)))
    (w : String) (A B C : Nat) (chart : ChartFor (j%2) w)
    (letters : List.ofFn (fun i => (letter48 w i).val)=digits w)
    (counts : profile (RowWord 1 w)=[A,B,C]) (cut : (letter48 w 47).val=1)
    (small : let v := (digits w).foldl (step (2*D) (j%(2*D)) down) origin
      ∃ t, v=(0,6*t,false) ∧ Nat.Coprime D t) :
    SeedProfile m j hm (openWord m w) (A*m) (B*m-1) (C*m) := by
  have fold (p : List Nat) (x : Vertex) (hx : x.2.1<6*m) :
      project (2*D) (p.foldl (step (2*m) j true) x)=
        p.foldl (step (2*D) (j%(2*D)) down) (project (2*D) x) ∧
      (p.foldl (step (2*m) j true) x).2.1<6*m := by
    induction p generalizing x with
    | nil => exact ⟨rfl,hx⟩
    | cons c p ih =>
      obtain ⟨eq,bound⟩ := ih (step (2*m) j true x c) (by
        change _%(3*(2*m))<6*m
        rw [show 3*(2*m)=6*m by omega]
        exact Nat.mod_lt _ (by omega : 0<6*m))
      rw [physical_step_projects (Nat.mul_dvd_mul_left 2 div) (by omega) (by omega)
        j true down central] at eq
      exact ⟨eq,bound⟩
  let v := (digits w).foldl (step (2*m) j true) origin
  obtain ⟨projection,bound⟩ := fold (digits w) origin (by change 0<6*m; omega)
  change project (2*D) v=(digits w).foldl (step (2*D) (j%(2*D)) down) origin at projection
  obtain ⟨t,ht,hcop⟩ := small
  have h := projection.trans ht
  have row : v.1=0 := congrArg Prod.fst h
  have side : v.2.2=false := congrArg (fun z : Vertex => z.2.2) h
  have height : v.2.1%(3*(2*D))=6*t := congrArg (fun z : Vertex => z.2.1) h
  rw [show 3*(2*D)=6*D by omega] at height
  let u := t+D*(v.2.1/(6*D))
  have copD : Nat.Coprime D u := by
    change Nat.gcd D (t+D*(v.2.1/(6*D)))=1
    rw [Nat.mul_comm D,Nat.gcd_add_mul_right_right]
    exact hcop
  have cop := Nat.Coprime.coprime_dvd_left support (copD.pow_left k)
  have hu : 6*u=v.2.1 := by
    rw [show 6*u=6*t+(6*D)*(v.2.1/(6*D)) by simp [u,Nat.mul_add,Nat.mul_assoc],←height]
    exact Nat.mod_add_div _ _
  have ret : v=(0,(6*u)%(6*m),false) :=
    Prod.ext row (Prod.ext (by rw [hu,Nat.mod_eq_of_lt bound]) side)
  obtain ⟨p,hi,hs,he⟩ := QuaternionSplitBase.quaternion_tour_open_path_of_residue w m j u hm even
    cop chart letters ret
  exact lift_seed m j hm w _ _ _ p hi hs he (open_profile w _ _ _ m hm counts cut)

#print axioms lift_seed_of_quotient
end GillibertFairTraversal.QuaternionFiniteQuotient