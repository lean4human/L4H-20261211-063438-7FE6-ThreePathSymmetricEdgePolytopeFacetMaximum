import CommonParityComparison
import OddPairMaximum

def Facets.benchmark (n : ℕ) : ℕ :=
  let k := (n + 1) / 2
  if n % 2 = 1 then
    Facets.count (2 * ((k - 2) / 2) + 1) (2 * ((k - 2 + 1) / 2) + 1) 2
  else
    Facets.count (2 * (k / 2)) (2 * ((k + 1) / 2)) 1

theorem Facets.ordered_pair_bound (n a b c : ℕ)
    (hn : 10 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (ht : a + b + c = n + 1) (hab : a % 2 = b % 2) :
    Facets.count a b c ≤ Facets.benchmark n := by
  let u := a / 2
  let v := b / 2
  let w := c / 2
  let k := (n + 1) / 2
  change Facets.count a b c ≤
    if n % 2 = 1 then Facets.count (2 * ((k - 2) / 2) + 1) (2 * ((k - 2 + 1) / 2) + 1) 2
    else Facets.count (2 * (k / 2)) (2 * ((k + 1) / 2)) 1
  by_cases hap : a % 2 = 0
  · have hau : a = 2 * u := by dsimp [u]; omega
    have hbv : b = 2 * v := by dsimp [v]; omega
    by_cases hcp : c % 2 = 0
    · have hcw : c = 2 * w := by dsimp [w]; omega
      have hnp : n % 2 = 1 := by omega
      have hsum : u + v + w = k := by dsimp [k]; omega
      have hbalanced : (k - 2) / 2 + (k - 2 + 1) / 2 = k - 2 := by omega
      simp only [hnp, ite_true, Facets.count, hap, show b % 2 = 0 by omega, hcp] at ⊢
      change Facets.aligned a b c ≤ Facets.count
        (2 * ((k - 2) / 2) + 1) (2 * ((k - 2 + 1) / 2) + 1) 2
      rw [hau, hbv, hcw]
      have hmin := Facets.common_even_bound u v w (by omega) (by omega) (by omega) (by omega)
      rw [hsum] at hmin
      refine hmin.trans ?_
      have h := Facets.odd_pair_ge_common_even ((k - 2) / 2) ((k - 2 + 1) / 2) (by omega)
      rwa [hbalanced] at h
    · have hcw : c = 2 * w + 1 := by dsimp [w]; omega
      have hnp : n % 2 ≠ 1 := by omega
      have hsum : u + v + w = k := by dsimp [k]; omega
      simp only [hnp, ite_false]
      have hx := Facets.even_pair_compare (u - 1) (v - 1) w
      have hx1 : 2 * (u - 1 + 1) = a := by omega
      have hx2 : 2 * (v - 1 + 1) = b := by omega
      have hx3 : u - 1 + (v - 1) + w + 2 = k := by omega
      have hx4 : u - 1 + (v - 1) + w + 3 = k + 1 := by omega
      rwa [hx1, hx2, ← hcw, hx3, hx4] at hx
  · have hau : a = 2 * u + 1 := by dsimp [u]; omega
    have hbv : b = 2 * v + 1 := by dsimp [v]; omega
    by_cases hcp : c % 2 = 0
    · have hcw : c = 2 * w := by dsimp [w]; omega
      have hnp : n % 2 = 1 := by omega
      have hsum : u + v + w + 1 = k := by dsimp [k]; omega
      simp only [hnp, ite_true]
      have hx := Facets.odd_pair_compare u v (w - 1) (by omega)
      have hx1 : 2 * (w - 1) + 2 = c := by omega
      have hx2 : u + v + (w - 1) = k - 2 := by omega
      rwa [← hau, ← hbv, hx1, hx2] at hx
    · have hcw : c = 2 * w + 1 := by dsimp [w]; omega
      have hnp : n % 2 ≠ 1 := by omega
      have hsum : u + v + w + 1 = k := by dsimp [k]; omega
      have hbalanced : k / 2 + (k + 1) / 2 = k := by omega
      simp only [hnp, ite_false]
      have hcount : Facets.count a b c = Facets.aligned a b c := by
        unfold Facets.count
        rw [ite_eq_left (show a % 2 = b % 2 ∧ b % 2 = c % 2 by omega)]
      rw [hcount, hau, hbv, hcw]
      have h := Facets.common_odd_bound u v w
      rw [hsum] at h
      refine h.trans ?_
      have hx := Facets.even_pair_ge_common_odd (k / 2) ((k + 1) / 2) (by omega) (by omega)
      rwa [hbalanced] at hx

theorem Facets.benchmark_bound (n a b c : ℕ)
    (hn : 10 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (ht : a + b + c = n + 1) :
    Facets.count a b c ≤ Facets.benchmark n := by
  by_cases hab : a % 2 = b % 2
  · exact Facets.ordered_pair_bound n a b c hn ha hb hc ht hab
  by_cases hac : a % 2 = c % 2
  · rw [Facets.count_swap_right]
    exact Facets.ordered_pair_bound n a c b hn ha hc hb (by omega) hac
  rw [Facets.count_swap_left, Facets.count_swap_right b]
  exact Facets.ordered_pair_bound n b c a hn hb hc ha (by omega) (by omega)
