import OddPairFormula
import VandermondeBound

theorem Facets.odd_pair_reduce_to_two (u v w : ℕ) (hu : 1 ≤ u) (hv : v ≤ u) :
    Facets.count (2 * u + 1) (2 * v + 1) (2 * w + 2) ≤
      Facets.count (2 * u + 1) (2 * (v + w) + 1) 2 := by
  by_cases hw : w = 0
  · simp [hw]
  let t := v + w
  have hx := Facets.aligned_le_vandermonde (2 * u) (2 * v) (2 * w + 2)
    (by omega) (by omega)
  have hy := Facets.aligned_le_vandermonde (2 * u + 1) (2 * v + 1) (2 * w + 1)
    (by omega) (by omega)
  have hxx : Facets.aligned (2 * u) (2 * v) (2 * w + 2) ≤
      Facets.central u * Facets.central (t + 1) := by
    rw [show 2 * v + (2 * w + 2) = 2 * (t + 1) by dsimp [t]; omega,
      show 2 * u / 2 = u by omega, show 2 * (t + 1) / 2 = t + 1 by omega] at hx
    exact hx
  have hyy : Facets.aligned (2 * u + 1) (2 * v + 1) (2 * w + 1) ≤
      (2 * u + 1).choose u * Facets.central (t + 1) := by
    rw [show 2 * v + 1 + (2 * w + 1) = 2 * (t + 1) by dsimp [t]; omega,
      show (2 * u + 1) / 2 = u by omega, show 2 * (t + 1) / 2 = t + 1 by omega] at hy
    exact hy
  have hc :=
    Facets.count_mixed (a := 2 * u + 1) (b := 2 * v + 1) (c := 2 * w + 2)
      (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at hc
  rw [show 2 * w + 2 - 1 = 2 * w + 1 by omega] at hc
  have hbound :
      Facets.count (2 * u + 1) (2 * v + 1) (2 * w + 2) ≤
        (2 * u + 1) * (2 * v + 1) * (Facets.central u * Facets.central (t + 1)) +
          (2 * w + 2) * ((2 * u + 1).choose u * Facets.central (t + 1)) := by
    rw [hc]
    gcongr
  have gain : (u + 1) * (2 * v + 1) + (2 * w + 2) ≤ 2 * u * t + u + t + 3 := by
    have hw' : 1 ≤ w := by omega
    have hu' : w ≤ u * w := by
      simpa only [one_mul] using Nat.mul_le_mul_right w hu
    have hv' : v ≤ u * w := hv.trans (by
      simpa only [mul_one] using Nat.mul_le_mul_left u hw')
    dsimp [t]
    have hadd : v + w ≤ 2 * (u * w) := by omega
    calc
      _ = 2 * u * v + u + v + w + 3 + (v + w) := by ring
      _ ≤ 2 * u * v + u + v + w + 3 + 2 * (u * w) := Nat.add_le_add_left hadd _
      _ = _ := by ring
  change _ ≤ Facets.count (2 * u + 1) (2 * t + 1) 2
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (u + 1) * (t + 1) by positivity)
  calc
    _ ≤ ((u + 1) * (t + 1)) *
        ((2 * u + 1) * (2 * v + 1) * (Facets.central u * Facets.central (t + 1)) +
          (2 * w + 2) * ((2 * u + 1).choose u * Facets.central (t + 1))) :=
      Nat.mul_le_mul_left _ hbound
    _ = 2 * ((2 * u + 1) * Facets.central u) * ((2 * t + 1) * Facets.central t) *
        ((u + 1) * (2 * v + 1) + (2 * w + 2)) := by
      calc
        _ = ((t + 1) * Facets.central (t + 1)) *
          ((2 * u + 1) * Facets.central u * ((u + 1) * (2 * v + 1)) +
            ((u + 1) * (2 * u + 1).choose u) * (2 * w + 2)) := by ring
        _ = _ := by rw [Facets.central_recurrence, Facets.odd_choose_step]; ring
    _ ≤ _ := by
      rw [Facets.odd_pair_two_scaled]
      exact Nat.mul_le_mul_left _ gain
