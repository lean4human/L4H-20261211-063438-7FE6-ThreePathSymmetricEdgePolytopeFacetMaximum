import FacetCount

open Finset
open scoped BigOperators

theorem Facets.aligned_le_vandermonde (a b c : ℕ)
    (hab : a % 2 = b % 2) (hbc : b % 2 = c % 2) :
    Facets.aligned a b c ≤ a.choose (a / 2) * (b + c).choose ((b + c) / 2) := by
  let s := min a (min b c)
  let m := (b + c) / 2
  let first := (b - s) / 2
  let second := (c - s) / 2
  let range := Finset.range (s + 1)
  have hpar : s % 2 = b % 2 := by
    have equalLength : s = a ∨ s = b ∨ s = c := by dsimp [s]; omega
    rcases equalLength with h | h | h <;> omega
  have hb : s ≤ b := by dsimp [s]; omega
  have hc : s ≤ c := by dsimp [s]; omega
  have sumShift :
      (∑ j ∈ range, b.choose (first + j) * c.choose (second + j)) =
        ∑ j ∈ range.image (fun i => first + i),
          b.choose j * c.choose (m - j) := by
    rw [Finset.sum_image (fun x _ y _ h => Nat.add_left_cancel h)]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hle : second + j ≤ c := by dsimp [second]; omega
    have hidx : c - (second + j) = m - (first + j) := by
      dsimp [m, first, second]
      omega
    rw [← hidx, Nat.choose_symm hle]
  have subset : range.image (fun i => first + i) ⊆ Finset.range (m + 1) := by
    rintro _ hj
    obtain ⟨j, hjRange, rfl⟩ := Finset.mem_image.mp hj
    have hj' : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjRange)
    apply Finset.mem_range.mpr
    dsimp [first, m]
    omega
  calc
    _ ≤ a.choose (a / 2) * (∑ j ∈ range, b.choose (first + j) * c.choose (second + j)) := by
      change (∑ j ∈ range, a.choose ((a - s) / 2 + j) * b.choose (first + j) *
        c.choose (second + j)) ≤ _
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      rw [mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.choose_le_middle _ a)
    _ ≤ a.choose (a / 2) * (∑ j ∈ Finset.range (m + 1), b.choose j * c.choose (m - j)) := by
      rw [sumShift]
      exact Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset subset)
    _ = _ := by
      change _ = a.choose (a / 2) * (b + c).choose m
      rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => b.choose i * c.choose j)]
