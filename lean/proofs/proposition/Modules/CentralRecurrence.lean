import FacetCount

theorem Facets.central_recurrence (u : ℕ) :
    (u + 1) * Facets.central (u + 1) = 2 * (2 * u + 1) * Facets.central u := by
  rw [Facets.central_succ_from_odd]
  have h := Nat.choose_mul_succ_eq (2 * u) u
  rw [show 2 * u + 1 - u = u + 1 by omega] at h
  unfold Facets.central
  calc
    _ = 2 * ((2 * u + 1).choose u * (u + 1)) := by ring
    _ = _ := by rw [← h]; ring

theorem Facets.central_positive (u : ℕ) : 0 < Facets.central u :=
  Nat.choose_pos (by omega)

theorem Facets.weighted_recurrence (u : ℕ) :
    (u + 1) * ((2 * (u + 1) + 1) * Facets.central (u + 1)) =
      (4 * (u + 1) + 2) * ((2 * u + 1) * Facets.central u) := by
  calc
    _ = (2 * (u + 1) + 1) * ((u + 1) * Facets.central (u + 1)) := by ring
    _ = _ := by rw [Facets.central_recurrence]; ring

theorem Facets.central_mul_le_transfer (u v : ℕ) (h : u ≤ v) :
    Facets.central (u + 1) * Facets.central v ≤
      Facets.central u * Facets.central (v + 1) := by
  have hcoeff : (v + 1) * (2 * u + 1) ≤ (u + 1) * (2 * v + 1) := by
    have he (x y : ℕ) : (x + 1) * (2 * y + 1) = 2 * x * y + x + 2 * y + 1 := by ring
    rw [he, he, show 2 * v * u = 2 * u * v by ring]
    omega
  have hm : 0 < (u + 1) * (v + 1) := by positivity
  apply Nat.le_of_mul_le_mul_left _ hm
  calc
    _ = 2 * ((v + 1) * (2 * u + 1)) * (Facets.central u * Facets.central v) := by
      calc
        _ = (v + 1) * ((u + 1) * Facets.central (u + 1)) * Facets.central v := by ring
        _ = _ := by rw [Facets.central_recurrence]; ring
    _ ≤ 2 * ((u + 1) * (2 * v + 1)) * (Facets.central u * Facets.central v) := by
      gcongr
    _ = _ := by
      rw [show ((u + 1) * (v + 1)) * (Facets.central u * Facets.central (v + 1)) =
        (u + 1) * ((v + 1) * Facets.central (v + 1)) * Facets.central u by ring]
      rw [Facets.central_recurrence]
      ring
