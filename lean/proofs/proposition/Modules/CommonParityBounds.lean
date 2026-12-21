import EvenPairMaximum
import OddPairFormula

open scoped BigOperators

theorem Facets.central_mul_le_minimum_ordered (m a b : ℕ) (hma : m ≤ a) (hab : a ≤ b) :
    Facets.central a * Facets.central b ≤ Facets.central m * Facets.central (a + b - m) := by
  suffices h : ∀ x y : ℕ, m ≤ x → x ≤ y →
      Facets.central x * Facets.central y ≤ Facets.central m * Facets.central (x + y - m) from
    h a b hma hab
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro y hmx hxy
    by_cases hx : x = m
    · subst x
      rw [show m + y - m = y by omega]
    · have hstep := Facets.central_mul_le_transfer (x - 1) y (by omega)
      rw [show x - 1 + 1 = x by omega] at hstep
      have hrest := ih (x - 1) (by omega) (y + 1) (by omega) (by omega)
      rw [show x - 1 + (y + 1) = x + y by omega] at hrest
      exact hstep.trans hrest

theorem Facets.central_mul_le_minimum (m a b : ℕ) (hma : m ≤ a) (hmb : m ≤ b) :
    Facets.central a * Facets.central b ≤ Facets.central m * Facets.central (a + b - m) := by
  rcases le_total a b with h | h
  · exact Facets.central_mul_le_minimum_ordered m a b hma h
  · rw [mul_comm (Facets.central a), Nat.add_comm a b]
    exact Facets.central_mul_le_minimum_ordered m b a hmb h

theorem Facets.common_odd_bound (a b c : ℕ) :
    Facets.aligned (2 * a + 1) (2 * b + 1) (2 * c + 1) ≤
      Facets.central (a + b + c + 1) := by
  have h := Facets.aligned_le_vandermonde (2 * a + 1) (2 * b + 1) (2 * c + 1)
    (by omega) (by omega)
  rw [show (2 * a + 1) / 2 = a by omega,
    show 2 * b + 1 + (2 * c + 1) = 2 * (b + c + 1) by omega,
    show 2 * (b + c + 1) / 2 = b + c + 1 by omega] at h
  change _ ≤ (2 * a + 1).choose a * Facets.central (b + c + 1) at h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (2 : ℕ) by decide)
  have hm := Facets.central_mul_le_minimum 1 (a + 1) (b + c + 1) (by omega) (by omega)
  rw [show a + 1 + (b + c + 1) - 1 = a + b + c + 1 by omega,
    show Facets.central 1 = 2 by decide] at hm
  calc
    _ ≤ 2 * ((2 * a + 1).choose a * Facets.central (b + c + 1)) := Nat.mul_le_mul_left _ h
    _ = Facets.central (a + 1) * Facets.central (b + c + 1) := by
      rw [Facets.central_succ_from_odd a, mul_assoc]
    _ ≤ _ := hm

theorem Facets.common_even_bound_left (a b c : ℕ) (ha : 2 ≤ a) (hbc : 2 ≤ b + c) :
    Facets.aligned (2 * a) (2 * b) (2 * c) ≤ 6 * Facets.central (a + b + c - 2) := by
  have h := Facets.aligned_le_vandermonde (2 * a) (2 * b) (2 * c) (by omega) (by omega)
  rw [show 2 * a / 2 = a by omega, show 2 * b + 2 * c = 2 * (b + c) by omega,
    show 2 * (b + c) / 2 = b + c by omega] at h
  change _ ≤ Facets.central a * Facets.central (b + c) at h
  have hm := Facets.central_mul_le_minimum 2 a (b + c) ha hbc
  rw [show Facets.central 2 = 6 by decide, ← Nat.add_assoc a b c] at hm
  exact h.trans hm

theorem Facets.common_even_bound (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (ht : 4 ≤ a + b + c) :
    Facets.aligned (2 * a) (2 * b) (2 * c) ≤ 6 * Facets.central (a + b + c - 2) := by
  by_cases ha2 : 2 ≤ a
  · exact Facets.common_even_bound_left a b c ha2 (by omega)
  by_cases hb2 : 2 ≤ b
  · rw [Facets.aligned_swap_left]
    simpa only [Nat.add_comm b a] using Facets.common_even_bound_left b a c hb2 (by omega)
  rw [Facets.aligned_swap_right, Facets.aligned_swap_left]
  simpa only [show c + a + b = a + b + c by omega] using
    Facets.common_even_bound_left c a b (by omega) (by omega)
