import OddPairBalance

theorem Facets.count_unit_pair (h : ℕ) (hh : 1 ≤ h) :
    Facets.count 1 1 (2 * h) = (2 * h + 1) * Facets.central h := by
  rw [Facets.count_mixed (by decide) (by omega)]
  have hx : Facets.aligned (1 - 1) (1 - 1) (2 * h) = Facets.central h := by
    norm_num [Facets.aligned_zero_left, Facets.central, show 2 * h / 2 = h by omega]
  have hy : Facets.aligned 1 1 (2 * h - 1) = Facets.central h := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hh
    rw [show h = j + 1 by omega]
    rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
    rw [Facets.aligned_swap_right, show (1 : ℕ) = 2 * 0 + 1 by decide,
      Facets.aligned_one, Facets.central_succ_from_odd]
    norm_num
  rw [hx, hy]
  ring

theorem Facets.unit_pair_compare_large (k : ℕ) :
    Facets.count 1 1 (2 * (k + 6)) ≤ Facets.count 3 (2 * (k + 4) + 1) 2 := by
  let x := k + 4
  change Facets.count 1 1 (2 * (x + 2)) ≤ Facets.count 3 (2 * x + 1) 2
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (x + 2) * (2 * (x + 1)) by positivity)
  have htarget : (2 * (x + 1)) * Facets.count 3 (2 * x + 1) 2 =
      12 * (2 * x + 1) * Facets.central x * (3 * x + 4) := by
    have ht := Facets.odd_pair_two_scaled 1 x
    norm_num [Facets.central] at ht
    change 2 * (x + 1) * Facets.count 3 (2 * x + 1) 2 =
      12 * (2 * x + 1) * (2 * x).choose x * (3 * x + 4)
    rw [ht]
    ring
  have hrec₁ := Facets.central_recurrence (x + 1)
  have hrec₂ := Facets.central_recurrence x
  have hcoeff : 8 * (2 * (x + 2) + 1) * (2 * (x + 1) + 1) ≤
      12 * (x + 2) * (3 * x + 4) := by
    dsimp [x]
    have he : 8 * (2 * (k + 4 + 2) + 1) * (2 * (k + 4 + 1) + 1) +
        (4 * k * k + 24 * k + 8) = 12 * (k + 4 + 2) * (3 * (k + 4) + 4) := by ring
    exact Nat.le.intro he
  calc
    _ = (2 * (2 * (x + 2) + 1)) * ((x + 1) * ((x + 2) * Facets.central (x + 2))) := by
      rw [Facets.count_unit_pair _ (by omega)]
      ring
    _ = (8 * (2 * (x + 2) + 1) * (2 * (x + 1) + 1)) * ((2 * x + 1) * Facets.central x) := by
      rw [hrec₁]
      calc
        _ = (2 * (2 * (x + 2) + 1)) * (2 * (2 * (x + 1) + 1)) *
          ((x + 1) * Facets.central (x + 1)) := by ring
        _ = _ := by rw [hrec₂]; ring
    _ ≤ (12 * (x + 2) * (3 * x + 4)) * ((2 * x + 1) * Facets.central x) :=
      Nat.mul_le_mul_right _ hcoeff
    _ = _ := by rw [mul_assoc (x + 2), htarget]; ring

theorem Facets.unit_pair_to_balanced (h : ℕ) (hh : 5 ≤ h) :
    Facets.count 1 1 (2 * h) ≤
      Facets.count (2 * ((h - 1) / 2) + 1) (2 * (h / 2) + 1) 2 := by
  by_cases h5 : h = 5
  · subst h
    decide
  have h6 : 6 ≤ h := by omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h6
  rw [show h = k + 6 by omega]
  refine (Facets.unit_pair_compare_large k).trans ?_
  have hb := Facets.odd_pair_two_balanced 1 (k + 4)
  rw [show 2 * 1 + 1 = 3 by decide,
    show 1 + (k + 4) = k + 6 - 1 by omega,
    show k + 6 - 1 + 1 = k + 6 by omega] at hb
  exact hb
