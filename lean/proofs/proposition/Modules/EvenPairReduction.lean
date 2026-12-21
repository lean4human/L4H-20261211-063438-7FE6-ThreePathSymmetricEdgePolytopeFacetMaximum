import CentralRecurrence
import VandermondeBound

theorem Facets.even_pair_reduce_to_one (u v w : ℕ) :
    Facets.count (2 * (u + 1)) (2 * (v + 1)) (2 * w + 1) ≤
      Facets.count (2 * (u + 1)) (2 * (v + w + 1)) 1 := by
  rw [Facets.count_even_pair_one u (v + w)]
  have hx := Facets.aligned_le_vandermonde (2 * u + 1) (2 * v + 1) (2 * w + 1)
      (by omega) (by omega)
  have hy := Facets.aligned_le_vandermonde (2 * (u + 1)) (2 * (v + 1)) (2 * w)
      (by omega) (by omega)
  have hxx :
      Facets.aligned (2 * u + 1) (2 * v + 1) (2 * w + 1) ≤
        (2 * u + 1).choose u * Facets.central (v + w + 1) := by
    have he : 2 * v + 1 + (2 * w + 1) = 2 * (v + w + 1) := by omega
    rw [he, show (2 * u + 1) / 2 = u by omega,
      show 2 * (v + w + 1) / 2 = v + w + 1 by omega] at hx
    exact hx
  have hyy :
      Facets.aligned (2 * (u + 1)) (2 * (v + 1)) (2 * w) ≤
        Facets.central (u + 1) * Facets.central (v + w + 1) := by
    have he : 2 * (v + 1) + 2 * w = 2 * (v + w + 1) := by omega
    rw [he, show 2 * (u + 1) / 2 = u + 1 by omega,
      show 2 * (v + w + 1) / 2 = v + w + 1 by omega] at hy
    exact hy
  rw [Facets.count_mixed (by omega) (by omega)]
  rw [show 2 * (u + 1) - 1 = 2 * u + 1 by omega,
      show 2 * (v + 1) - 1 = 2 * v + 1 by omega,
      show 2 * w + 1 - 1 = 2 * w by omega]
  calc
    _ ≤ 2 * (u + 1) * (2 * (v + 1)) * ((2 * u + 1).choose u * Facets.central (v + w + 1)) +
        (2 * w + 1) * (Facets.central (u + 1) * Facets.central (v + w + 1)) := by gcongr
    _ = (2 * (u + 1) * (v + 1) + 2 * w + 1) *
        Facets.central (u + 1) * Facets.central (v + w + 1) := by
      rw [Facets.central_succ_from_odd u]
      ring
    _ ≤ _ := by
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_right
      have hm := Nat.mul_le_mul_right w (show 2 ≤ 2 * (u + 1) by omega)
      calc
        _ ≤ 2 * (u + 1) * (v + 1) + 2 * (u + 1) * w + 1 := by omega
        _ = _ := by ring
