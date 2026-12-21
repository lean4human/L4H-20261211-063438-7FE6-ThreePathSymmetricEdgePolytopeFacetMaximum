import OddUnitPair
import OddPairReduction

theorem Facets.odd_pair_compare_ordered (u v w : ℕ) (hv : v ≤ u) (hn : 4 ≤ u + v + w) :
    Facets.count (2 * u + 1) (2 * v + 1) (2 * w + 2) ≤
      Facets.count (2 * ((u + v + w) / 2) + 1) (2 * ((u + v + w + 1) / 2) + 1) 2 := by
  by_cases hu : 1 ≤ u
  · exact (Facets.odd_pair_reduce_to_two u v w hu hv).trans (by
      simpa only [← Nat.add_assoc u v w] using Facets.odd_pair_two_balanced u (v + w))
  · have hu' : u = 0 := by omega
    have hv' : v = 0 := by omega
    subst u
    subst v
    simpa [show 2 * (w + 1) = 2 * w + 2 by ring] using
      Facets.unit_pair_to_balanced (w + 1) (by omega)

theorem Facets.odd_pair_compare (u v w : ℕ) (hn : 4 ≤ u + v + w) :
    Facets.count (2 * u + 1) (2 * v + 1) (2 * w + 2) ≤
      Facets.count (2 * ((u + v + w) / 2) + 1) (2 * ((u + v + w + 1) / 2) + 1) 2 := by
  rcases le_total v u with h | h
  · exact Facets.odd_pair_compare_ordered u v w h hn
  · rw [Facets.count_swap_left (2 * u + 1)]
    simpa only [Nat.add_comm v u] using Facets.odd_pair_compare_ordered v u w h (by omega)
