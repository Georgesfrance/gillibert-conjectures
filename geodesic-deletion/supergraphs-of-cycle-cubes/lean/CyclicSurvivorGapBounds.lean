import CyclicSurvivorGapOrder

namespace GillibertGeodesicDeletion

/-- Three-window coverage bounds an ordinary gap in the ordered list of
cyclic survivor residues. Here T consists of natural representatives. -/
theorem consecutive_survivor_residue_gap_le_three
    (n : ℕ) (T : Finset ℕ)
    (hbound : ∀ z∈T,z<n)
    (hcover : ∀ z,z<n → z∈T ∨ (z+1)%n∈T ∨ (z+2)%n∈T)
    (a b : ℕ) (hb : b∈T)
    (hgap : ∀ z,a<z → z<b → z∉T) : b≤a+3 := by
  by_contra hn
  have hbn : b<n := hbound b hb
  have hz : a+1<n := by omega
  rcases hcover (a+1) hz with h | h | h
  · exact hgap (a+1) (by omega) (by omega) h
  · rw [Nat.mod_eq_of_lt (by omega : a+1+1<n)] at h
    exact hgap (a+1+1) (by omega) (by omega) h
  · rw [Nat.mod_eq_of_lt (by omega : a+1+2<n)] at h
    exact hgap (a+1+2) (by omega) (by omega) h

/-- Coverage also bounds the wrap gap from the largest residue to the
smallest. The min/max assumptions are explicit bounds on all survivors. -/
theorem wrap_survivor_residue_gap_le_three
    (n : ℕ) (hn : 7≤n) (T : Finset ℕ)
    (hcover : ∀ z,z<n → z∈T ∨ (z+1)%n∈T ∨ (z+2)%n∈T)
    (lo hi : ℕ) (hhi : hi<n)
    (hinterval : ∀ z∈T,lo≤z ∧ z≤hi) : n+lo-hi≤3 := by
  by_contra hgap
  have hgap' : 3<n+lo-hi := by omega
  have hnpos : 0<n := by omega
  have outside (d : ℕ) (hd1 : 1≤d) (hd3 : d≤3) : (hi+d)%n∉T := by
    intro hm
    have hbounds := hinterval ((hi+d)%n) hm
    rcases cyclic_wrap_window_outside_interval n lo hi d hn hhi hgap' hd1 hd3 with h | h
    · omega
    · omega
  rcases hcover ((hi+1)%n) (Nat.mod_lt _ hnpos) with h | h | h
  · exact outside 1 (by omega) (by omega) h
  · have he : ((hi+1)%n+1)%n=(hi+2)%n := by
      simpa only [Nat.add_assoc,show 1+1=2 from rfl] using Nat.mod_add_mod (hi+1) n 1
    rw [he] at h
    exact outside 2 (by omega) (by omega) h
  · have he : ((hi+1)%n+2)%n=(hi+3)%n := by
      simpa only [Nat.add_assoc,show 1+2=3 from rfl] using Nat.mod_add_mod (hi+1) n 2
    rw [he] at h
    exact outside 3 (by omega) (by omega) h

#print axioms consecutive_survivor_residue_gap_le_three
#print axioms wrap_survivor_residue_gap_le_three
end GillibertGeodesicDeletion
