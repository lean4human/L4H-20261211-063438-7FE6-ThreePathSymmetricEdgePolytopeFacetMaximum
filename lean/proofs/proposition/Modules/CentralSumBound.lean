import Mathlib

def facetMiddle (a : ℕ) : ℕ := a.choose (a / 2)

theorem facet_binomial_prefix_bound (b m : ℕ) :
    (∑ j ∈ Finset.range (m+1), b.choose j) ≤ 2^b := by
  rw [← Nat.sum_range_choose]
  by_cases h : m ≤ b
  · exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr (by omega)) (fun _ _ _ => Nat.zero_le _)
  · apply le_of_eq
    symm
    apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
    intro j hj hj'
    exact Nat.choose_eq_zero_of_lt (by
      simp only [Finset.mem_range] at hj hj'
      omega)

theorem facet_middle_add_le (a b : ℕ) :
    facetMiddle (a+b) ≤ (b+1)*facetMiddle a*facetMiddle b := by
  unfold facetMiddle
  rw [Nat.add_comm a b, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    _ ≤ ∑ j ∈ Finset.range ((b+a)/2+1), b.choose j * a.choose (a/2) := by
      apply Finset.sum_le_sum
      intro j _
      exact Nat.mul_le_mul_left _ (Nat.choose_le_middle _ a)
    _ = (∑ j ∈ Finset.range ((b+a)/2+1), b.choose j) * a.choose (a/2) := by
      rw [Finset.sum_mul]
    _ ≤ 2^b * a.choose (a/2) :=
      Nat.mul_le_mul_right _ (facet_binomial_prefix_bound _ _)
    _ ≤ _ := by
      rw [← Nat.sum_range_choose]
      have h : (∑ j ∈ Finset.range (b+1), b.choose j) ≤ (b+1)*b.choose (b/2) := by
        calc
          _ ≤ ∑ j ∈ Finset.range (b+1), b.choose (b/2) :=
            Finset.sum_le_sum (fun j _ => Nat.choose_le_middle j b)
          _ = _ := by simp [Finset.sum_const, Finset.card_range]
      exact (Nat.mul_le_mul_right _ h).trans (by
        rw [mul_right_comm])

theorem facet_common_odd_bound (a b : ℕ) (ha : 2 ≤ a) :
    facetMiddle (a+b) ≤ (a*b/2+1)*facetMiddle a*facetMiddle b := by
  have h : b+1 ≤ a*b/2+1 := by
    have hprod := Nat.mul_le_mul_right b ha
    omega
  exact (facet_middle_add_le a b).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h))

theorem facet_common_even_bound (a b : ℕ) (ha : 3 ≤ a) (hb : 1 ≤ b) :
    6*facetMiddle ((a-1)+(b-1)) ≤ 2*a*b*facetMiddle (a-1)*facetMiddle (b-1) := by
  have h := facet_middle_add_le (a-1) (b-1)
  rw [Nat.sub_add_cancel hb] at h
  calc
    _ ≤ 6*(b*facetMiddle (a-1)*facetMiddle (b-1)) := Nat.mul_le_mul_left _ h
    _ = (2*3)*b*facetMiddle (a-1)*facetMiddle (b-1) := by ring
    _ ≤ _ := by gcongr
