import CentralSumBound
import CommonParityBounds

theorem Facets.facetMiddle_even (a : ℕ) : facetMiddle (2 * a) = Facets.central a := by
  simp [facetMiddle, Facets.central]

theorem Facets.even_pair_ge_common_odd (u v : ℕ) (hu : 1 ≤ u) (hv : 1 ≤ v) :
    Facets.central (u + v) ≤ Facets.count (2 * u) (2 * v) 1 := by
  have h := facet_common_odd_bound (2 * u) (2 * v) (by omega)
  rw [show 2 * u + 2 * v = 2 * (u + v) by ring,
    show 2 * u * (2 * v) / 2 = 2 * u * v by
      rw [show 2 * u * (2 * v) = (2 * u * v) * 2 by ring]; simp,
    Facets.facetMiddle_even, Facets.facetMiddle_even, Facets.facetMiddle_even] at h
  rw [Facets.count_even_pair_one_weight hu hv]
  exact h

theorem Facets.odd_pair_ge_common_even_left (u v : ℕ) (hu : 1 ≤ u) :
    6 * Facets.central (u + v) ≤ Facets.count (2 * u + 1) (2 * v + 1) 2 := by
  have h := facet_common_even_bound (2 * u + 1) (2 * v + 1) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at h
  rw [show 2 * u + 2 * v = 2 * (u + v) by ring, Facets.facetMiddle_even,
    Facets.facetMiddle_even, Facets.facetMiddle_even] at h
  rw [Facets.count_mixed (by omega) (by omega)]
  simp only [Nat.add_sub_cancel, Nat.reduceSub, Facets.aligned_two]
  calc
    _ ≤ 2 * (2 * u + 1) * (2 * v + 1) * Facets.central u * Facets.central v := h
    _ = (2 * u + 1) * (2 * v + 1) * (2 * Facets.central u * Facets.central v) := by ring
    _ ≤ _ := by
      apply le_trans _ (Nat.le_add_right _ _)
      exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

theorem Facets.odd_pair_ge_common_even (u v : ℕ) (huv : 1 ≤ u + v) :
    6 * Facets.central (u + v) ≤ Facets.count (2 * u + 1) (2 * v + 1) 2 := by
  by_cases hu : 1 ≤ u
  · exact Facets.odd_pair_ge_common_even_left u v hu
  · rw [Facets.count_swap_left, Nat.add_comm u v]
    exact Facets.odd_pair_ge_common_even_left v u (by omega)
