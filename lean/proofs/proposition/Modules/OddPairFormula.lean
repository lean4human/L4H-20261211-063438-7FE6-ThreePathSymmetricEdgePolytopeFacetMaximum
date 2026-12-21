import CentralRecurrence

open Finset
open scoped BigOperators

def Facets.offCenter (u : ℕ) : ℕ := (2 * u).choose (u + 1)

theorem Facets.offCenter_step (u : ℕ) :
    (u + 1) * Facets.offCenter u = u * Facets.central u := by
  have h := Nat.choose_succ_right_eq (2 * u) u
  rw [show 2 * u - u = u by omega] at h
  simpa [Facets.offCenter, Facets.central, mul_comm] using h

theorem Facets.odd_choose_step (u : ℕ) :
    (u + 1) * (2 * u + 1).choose u = (2 * u + 1) * Facets.central u := by
  have h := Nat.choose_mul_succ_eq (2 * u) u
  rw [show 2 * u + 1 - u = u + 1 by omega] at h
  simpa [Facets.central, mul_comm] using h.symm

theorem Facets.aligned_zero_left (b c : ℕ) :
    Facets.aligned 0 b c = b.choose (b / 2) * c.choose (c / 2) := by
  rw [Facets.aligned_swap_left, Facets.aligned_swap_right, Facets.aligned_zero]

theorem Facets.aligned_two (u v : ℕ) :
    Facets.aligned (2 * u) (2 * v) 2 =
      2 * Facets.central u * Facets.central v + 2 * Facets.offCenter u * Facets.offCenter v := by
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · simp [Facets.aligned_zero_left, Facets.central, Facets.offCenter]
    ring
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · rw [Facets.aligned_swap_left]
    simp [Facets.aligned_zero_left, Facets.central, Facets.offCenter, mul_comm]
  have hm : min (2 * u) (min (2 * v) 2) = 2 := by omega
  have hdu : (2 * u - 2) / 2 = u - 1 := by omega
  have hdv : (2 * v - 2) / 2 = v - 1 := by omega
  have su := Nat.choose_symm (show u + 1 ≤ 2 * u by omega)
  have sv := Nat.choose_symm (show v + 1 ≤ 2 * v by omega)
  rw [show 2 * u - (u + 1) = u - 1 by omega] at su
  rw [show 2 * v - (v + 1) = v - 1 by omega] at sv
  unfold Facets.aligned Facets.central Facets.offCenter
  rw [hm, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hdu, hdv]
  rw [show u - 1 + 2 = u + 1 by omega, show v - 1 + 2 = v + 1 by omega,
    show u - 1 + 1 = u by omega, show v - 1 + 1 = v by omega]
  simp [← su, ← sv]
  ring

theorem Facets.odd_pair_two_scaled (u v : ℕ) :
    ((u + 1) * (v + 1)) * Facets.count (2 * u + 1) (2 * v + 1) 2 =
      2 * ((2 * u + 1) * Facets.central u) * ((2 * v + 1) * Facets.central v) *
        (2 * u * v + u + v + 3) := by
  rw [Facets.count_mixed (by omega) (by omega)]
  simp only [Nat.add_sub_cancel, Nat.reduceSub, Facets.aligned_two, Facets.aligned_one]
  calc
    _ = 2 * (2 * u + 1) * (2 * v + 1) *
          (((u + 1) * (v + 1)) * (Facets.central u * Facets.central v) +
            ((u + 1) * Facets.offCenter u) * ((v + 1) * Facets.offCenter v)) +
          4 * ((u + 1) * (2 * u + 1).choose u) * ((v + 1) * (2 * v + 1).choose v) := by ring
    _ = _ := by
      rw [Facets.offCenter_step, Facets.offCenter_step, Facets.odd_choose_step, Facets.odd_choose_step]
      ring
