import EvenPairBalance
import EvenPairReduction

theorem Facets.count_even_pair_one_weight {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    Facets.count (2 * u) (2 * v) 1 = Facets.evenPairWeight u v := by
  cases u with
  | zero => omega
  | succ u =>
    cases v with
    | zero => omega
    | succ v => exact Facets.count_even_pair_one u v

theorem Facets.even_pair_compare (u v w : ℕ) :
    Facets.count (2 * (u + 1)) (2 * (v + 1)) (2 * w + 1) ≤
      Facets.count (2 * ((u + v + w + 2) / 2)) (2 * ((u + v + w + 3) / 2)) 1 := by
  have hcount := Facets.even_pair_reduce_to_one u v w
  rw [Facets.count_even_pair_one_weight (by omega) (by omega)] at hcount
  rw [Facets.count_even_pair_one_weight (by omega) (by omega)]
  apply hcount.trans
  have huvs : (u + 1) + (v + w + 1) = u + v + w + 2 := by omega
  have huvss : u + v + w + 2 + 1 = u + v + w + 3 := by omega
  rcases le_total (u + 1) (v + w + 1) with h | h
  · simpa only [huvs, huvss] using Facets.evenPairWeight_balanced_ordered _ _ h
  · rw [Facets.evenPairWeight_comm (u + 1)]
    simpa only [show (v + w + 1) + (u + 1) = u + v + w + 2 by omega, huvss] using
      Facets.evenPairWeight_balanced_ordered _ _ h
