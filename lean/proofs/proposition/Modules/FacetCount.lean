import Mathlib

open scoped BigOperators

def Facets.aligned (a b c : ℕ) : ℕ :=
  let shortest := min a (min b c)
  ∑ j ∈ Finset.range (shortest + 1),
    a.choose ((a - shortest) / 2 + j) * b.choose ((b - shortest) / 2 + j) *
      c.choose ((c - shortest) / 2 + j)

def Facets.shortened (p a : ℕ) : ℕ :=
  if a % 2 = p then a - 1 else a

def Facets.zeroChoices (p a : ℕ) : ℕ :=
  if a % 2 = p then a else 1

def Facets.withZeros (p a b c : ℕ) : ℕ :=
  Facets.zeroChoices p a * Facets.zeroChoices p b * Facets.zeroChoices p c *
    Facets.aligned (Facets.shortened p a) (Facets.shortened p b) (Facets.shortened p c)

def Facets.count (a b c : ℕ) : ℕ :=
  if a % 2 = b % 2 ∧ b % 2 = c % 2 then Facets.aligned a b c
  else Facets.withZeros 0 a b c + Facets.withZeros 1 a b c

theorem Facets.aligned_swap_left (a b c : ℕ) : Facets.aligned a b c = Facets.aligned b a c := by
  unfold Facets.aligned
  rw [show min a (min b c) = min b (min a c) by omega]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (a.choose _) (b.choose _)]

theorem Facets.aligned_swap_right (a b c : ℕ) : Facets.aligned a b c = Facets.aligned a c b := by
  unfold Facets.aligned
  rw [min_comm b c]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem Facets.count_swap_left (a b c : ℕ) : Facets.count a b c = Facets.count b a c := by
  unfold Facets.count
  simp only [show (a % 2 = b % 2 ∧ b % 2 = c % 2) ↔
    (b % 2 = a % 2 ∧ a % 2 = c % 2) by omega]
  split
  · apply Facets.aligned_swap_left
  · unfold Facets.withZeros
    simp only [Facets.aligned_swap_left (Facets.shortened 0 a) (Facets.shortened 0 b),
      Facets.aligned_swap_left (Facets.shortened 1 a) (Facets.shortened 1 b)]
    ring

theorem Facets.count_swap_right (a b c : ℕ) : Facets.count a b c = Facets.count a c b := by
  unfold Facets.count
  simp only [show (a % 2 = b % 2 ∧ b % 2 = c % 2) ↔
    (a % 2 = c % 2 ∧ c % 2 = b % 2) by omega]
  split
  · apply Facets.aligned_swap_right
  · unfold Facets.withZeros
    simp only [Facets.aligned_swap_right (Facets.shortened 0 a) (Facets.shortened 0 b) (Facets.shortened 0 c),
      Facets.aligned_swap_right (Facets.shortened 1 a) (Facets.shortened 1 b) (Facets.shortened 1 c)]
    ring

theorem Facets.count_mixed {a b c : ℕ} (hab : a % 2 = b % 2) (hbc : b % 2 ≠ c % 2) :
    Facets.count a b c = a * b * Facets.aligned (a - 1) (b - 1) c +
      c * Facets.aligned a b (c - 1) := by
  unfold Facets.count Facets.withZeros Facets.shortened Facets.zeroChoices
  by_cases ha : a % 2 = 0
  · have hb : b % 2 = 0 := hab.symm.trans ha
    have hc : c % 2 = 1 := by omega
    simp [ha, hb, hc]
  · have ha' : a % 2 = 1 := by omega
    have hb : b % 2 = 1 := hab.symm.trans ha'
    have hc : c % 2 = 0 := by omega
    simp [ha', hb, hc, add_comm]

theorem Facets.aligned_zero (a b : ℕ) :
    Facets.aligned a b 0 = a.choose (a / 2) * b.choose (b / 2) := by
  simp [Facets.aligned]

theorem Facets.aligned_one (u v : ℕ) :
    Facets.aligned (2 * u + 1) (2 * v + 1) 1 =
      2 * ((2 * u + 1).choose u) * ((2 * v + 1).choose v) := by
  have hm : min (2 * u + 1) (min (2 * v + 1) 1) = 1 := by omega
  have hu : 2 * u + 1 - (u + 1) = u := by omega
  have hv : 2 * v + 1 - (v + 1) = v := by omega
  have su := Nat.choose_symm (show u + 1 ≤ 2 * u + 1 by omega)
  have sv := Nat.choose_symm (show v + 1 ≤ 2 * v + 1 by omega)
  rw [hu] at su
  rw [hv] at sv
  unfold Facets.aligned
  rw [hm, Finset.sum_range_succ, Finset.sum_range_one]
  simp [← su, ← sv]
  ring

def Facets.central (u : ℕ) : ℕ := (2 * u).choose u

theorem Facets.central_succ_from_odd (u : ℕ) :
    Facets.central (u + 1) = 2 * (2 * u + 1).choose u := by
  have h : 2 * (u + 1) = (2 * u + 1) + 1 := by omega
  have he : 2 * u + 1 - (u + 1) = u := by omega
  have hs := Nat.choose_symm (show u + 1 ≤ 2 * u + 1 by omega)
  rw [he] at hs
  unfold Facets.central
  rw [h, Nat.choose_succ_succ, ← hs]
  omega

theorem Facets.count_even_pair_one (u v : ℕ) :
    Facets.count (2 * (u + 1)) (2 * (v + 1)) 1 =
      (2 * (u + 1) * (v + 1) + 1) * Facets.central (u + 1) * Facets.central (v + 1) := by
  rw [Facets.count_mixed (by omega) (by omega)]
  rw [show 2 * (u + 1) - 1 = 2 * u + 1 by omega,
      show 2 * (v + 1) - 1 = 2 * v + 1 by omega]
  rw [Facets.aligned_one]
  simp only [Nat.reduceSub, Facets.aligned_zero, Facets.central, one_mul]
  rw [show 2 * (u + 1) / 2 = u + 1 by omega, show 2 * (v + 1) / 2 = v + 1 by omega]
  change _ = (2 * (u + 1) * (v + 1) + 1) * Facets.central (u + 1) * Facets.central (v + 1)
  change _ + Facets.central (u + 1) * Facets.central (v + 1) = _
  rw [Facets.central_succ_from_odd u, Facets.central_succ_from_odd v]
  ring
