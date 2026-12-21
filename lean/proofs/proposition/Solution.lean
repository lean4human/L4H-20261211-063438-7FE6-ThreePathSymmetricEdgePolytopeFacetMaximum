import Target
import FacetMaximum

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  dsimp only
  intro n a b c hn ha hb hc ht
  let k := (n + 1) / 2
  change Facets.count a b c ≤
    if n % 2 = 1 then
      if k % 2 = 0 then Facets.count (k - 1) (k - 1) 2
      else Facets.count k (k - 2) 2
    else
      if k % 2 = 0 then Facets.count k k 1
      else Facets.count (k + 1) (k - 1) 1
  have h := Facets.benchmark_bound n a b c hn ha hb hc ht
  change Facets.count a b c ≤
    if n % 2 = 1 then
      Facets.count (2 * ((k - 2) / 2) + 1) (2 * ((k - 2 + 1) / 2) + 1) 2
    else
      Facets.count (2 * (k / 2)) (2 * ((k + 1) / 2)) 1 at h
  have hk : 5 ≤ k := by dsimp [k]; omega
  by_cases hno : n % 2 = 1
  · simp only [hno, ite_true] at h ⊢
    by_cases hke : k % 2 = 0
    · simp only [hke, ite_true]
      rwa [show 2 * ((k - 2) / 2) + 1 = k - 1 by omega,
        show 2 * ((k - 2 + 1) / 2) + 1 = k - 1 by omega] at h
    · simp only [hke, ite_false]
      rw [Facets.count_swap_left k]
      rwa [show 2 * ((k - 2) / 2) + 1 = k - 2 by omega,
        show 2 * ((k - 2 + 1) / 2) + 1 = k by omega] at h
  · simp only [hno, ite_false] at h ⊢
    by_cases hke : k % 2 = 0
    · simp only [hke, ite_true]
      rwa [show 2 * (k / 2) = k by omega, show 2 * ((k + 1) / 2) = k by omega] at h
    · simp only [hke, ite_false]
      rw [Facets.count_swap_left (k + 1)]
      rwa [show 2 * (k / 2) = k - 1 by omega,
        show 2 * ((k + 1) / 2) = k + 1 by omega] at h
