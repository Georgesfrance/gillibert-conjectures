import Init
namespace GillibertFairTraversal.CyclicLift

def fmod (m n : Nat) (hm : 0 < m) : Fin m := ⟨n % m, Nat.mod_lt _ hm⟩

theorem nodup_ofFn_of_injective {n : Nat} {A : Type} (f : Fin n -> A)
    (hf : forall i j, f i = f j -> i = j) : (List.ofFn f).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.nodup_cons]
    constructor
    . intro h
      obtain ⟨i, hi⟩ := List.mem_ofFn.mp h
      have he := hf i.succ 0 hi
      have hv := congrArg Fin.val he
      simp at hv
    . apply ih
      intro i j he
      have hh := congrArg Fin.val (hf i.succ j.succ he)
      apply Fin.ext
      simpa using hh

theorem fin_surjective_of_injective {n : Nat} (f : Fin n -> Fin n)
    (hf : forall i j, f i = f j -> i = j) : forall y, exists x, f x = y := by
  classical
  intro y
  apply Classical.byContradiction
  intro h
  have hinj : forall i j, (f i).val = (f j).val -> i = j := by
    intro i j he
    exact hf i j (Fin.ext he)
  have hnd := nodup_ofFn_of_injective (fun i => (f i).val) hinj
  have hsub : List.ofFn (fun i => (f i).val) ⊆ (List.range n).erase y.val := by
    intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    apply (List.mem_erase_of_ne ?_).mpr
    . exact List.mem_range.mpr (f i).isLt
    . intro he
      exact h ⟨i,Fin.ext he⟩
  have hh := hnd.length_le_of_subset hsub
  have hy : y.val ∈ List.range n := List.mem_range.mpr y.isLt
  simp only [List.length_ofFn, List.length_erase, List.length_range, hy, if_pos] at hh
  have := y.isLt
  omega

theorem mul_mod_cancel_of_coprime {m v x y : Nat}
    (hc : Nat.Coprime m v) (hx : x < m) (hy : y < m)
    (he : (v*x)%m = (v*y)%m) : x = y := by
  suffices hs : forall x y, x < m -> y < m -> y <= x ->
      (v*x)%m = (v*y)%m -> x = y by
    by_cases hxy : y <= x
    . exact hs x y hx hy hxy he
    . exact (hs y x hy hx (by omega) he.symm).symm
  intro x y hx hy hxy he
  have hd : m ∣ v*(x-y) := by
    refine ⟨(v*x)/m-(v*y)/m,?_⟩
    calc
      v*(x-y) = v*x-v*y := Nat.mul_sub_left_distrib _ _ _
      _ = ((v*x)%m+m*((v*x)/m))-((v*y)%m+m*((v*y)/m)) := by
        rw [Nat.mod_add_div, Nat.mod_add_div]
      _ = m*((v*x)/m-(v*y)/m) := by rw [he, Nat.add_sub_add_left, Nat.mul_sub_left_distrib]
  have hd' := hc.dvd_of_dvd_mul_left hd
  have hz : x-y = 0 := by
    apply Classical.byContradiction
    intro h
    have := Nat.le_of_dvd (by omega : 0 < x-y) hd'
    omega
  omega

def orbit (m v : Nat) (hm : 0 < m) (j : Fin m) : Fin m := fmod m (v*j.val) hm

theorem orbit_injective {m v : Nat} (hm : 0 < m) (hc : Nat.Coprime m v) :
    forall i j, orbit m v hm i = orbit m v hm j -> i = j := by
  intro i j he
  apply Fin.ext
  exact mul_mod_cancel_of_coprime hc i.isLt j.isLt (congrArg Fin.val he)

theorem orbit_surjective {m v : Nat} (hm : 0 < m) (hc : Nat.Coprime m v) :
    forall x, exists j, orbit m v hm j = x :=
  fin_surjective_of_injective _ (orbit_injective hm hc)


def addMod (m : Nat) (hm : 0 < m) (x : Fin m) (v : Nat) : Fin m :=
  fmod m (x.val+v) hm

theorem orbit_successor {m v : Nat} (hm : 0 < m) (j : Fin m) :
    orbit m v hm (fmod m (j.val+1) hm) = addMod m hm (orbit m v hm j) v := by
  apply Fin.ext
  change (v*((j.val+1)%m))%m = ((v*j.val)%m+v)%m
  rw [Nat.mul_mod, Nat.mod_mod, <- Nat.mul_mod]
  simp only [Nat.mul_add, Nat.mul_one, Nat.add_mod, Nat.mod_mod]

theorem eleven_power_unit_18 (k : Nat) : Nat.Coprime (11^k) 18 :=
  (show Nat.Coprime 11 18 by decide).pow_left k

theorem eleven_power_unit_19 (k : Nat) : Nat.Coprime (11^k) 19 :=
  (show Nat.Coprime 11 19 by decide).pow_left k

theorem eleven_power_unit_31 (k : Nat) : Nat.Coprime (11^k) 31 :=
  (show Nat.Coprime 11 31 by decide).pow_left k

theorem eleven_power_unit_101 (k : Nat) : Nat.Coprime (11^k) 101 :=
  (show Nat.Coprime 11 101 by decide).pow_left k

#print axioms eleven_power_unit_18
#print axioms eleven_power_unit_19
#print axioms eleven_power_unit_31
#print axioms eleven_power_unit_101
#print axioms orbit_successor
#print axioms orbit_injective
#print axioms orbit_surjective
end GillibertFairTraversal.CyclicLift
