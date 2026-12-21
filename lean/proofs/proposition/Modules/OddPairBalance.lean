import OddPairFormula

def Facets.weightedCentral (u : ℕ) : ℕ := (2 * u + 1) * Facets.central u

theorem Facets.weightedCentral_balance (u v : ℕ) (huv : u ≤ v) :
    Facets.weightedCentral u * Facets.weightedCentral (v + 1) ≤
      Facets.weightedCentral (u + 1) * Facets.weightedCentral v := by
  have hcoeff : (u + 1) * (4 * (v + 1) + 2) ≤ (v + 1) * (4 * (u + 1) + 2) := by
    have he (x y : ℕ) : (x + 1) * (4 * (y + 1) + 2) = 4 * (x + 1) * (y + 1) + 2 * (x + 1) := by ring
    rw [he, he, show 4 * (v + 1) * (u + 1) = 4 * (u + 1) * (v + 1) by ring]
    omega
  have hrec (t : ℕ) : (t + 1) * Facets.weightedCentral (t + 1) =
      (4 * (t + 1) + 2) * Facets.weightedCentral t := Facets.weighted_recurrence t
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (u + 1) * (v + 1) by positivity)
  calc
    _ = ((u + 1) * (4 * (v + 1) + 2)) * (Facets.weightedCentral u * Facets.weightedCentral v) := by
      calc
        _ = (u + 1) * ((v + 1) * Facets.weightedCentral (v + 1)) * Facets.weightedCentral u := by ring
        _ = _ := by rw [hrec]; ring
    _ ≤ ((v + 1) * (4 * (u + 1) + 2)) * (Facets.weightedCentral u * Facets.weightedCentral v) :=
      Nat.mul_le_mul_right _ hcoeff
    _ = _ := by rw [show ((u + 1) * (v + 1)) *
        (Facets.weightedCentral (u + 1) * Facets.weightedCentral v) =
        (v + 1) * ((u + 1) * Facets.weightedCentral (u + 1)) * Facets.weightedCentral v by ring, hrec]; ring

noncomputable def Facets.oddCorrection (s p : ℚ) : ℚ :=
  (2 * p + s + 3) / (p + s + 1)

theorem Facets.oddCorrection_mono (s p q : ℚ) (hs : 1 ≤ s) (hp : 0 ≤ p) (hpq : p ≤ q) :
    Facets.oddCorrection s p ≤ Facets.oddCorrection s q := by
  unfold Facets.oddCorrection
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have hgain := mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr hs)
  linear_combination hgain

theorem Facets.odd_pair_two_rational (u v : ℕ) :
    (Facets.count (2 * u + 1) (2 * v + 1) 2 : ℚ) =
      2 * ((Facets.weightedCentral u : ℚ) * (Facets.weightedCentral v : ℚ)) *
        Facets.oddCorrection ((u : ℚ) + v) ((u : ℚ) * v) := by
  unfold Facets.oddCorrection
  rw [← mul_div_assoc, eq_div_iff (by positivity)]
  have h := Facets.odd_pair_two_scaled u v
  change _ = 2 * Facets.weightedCentral u * Facets.weightedCentral v * _ at h
  exact_mod_cast (show
    Facets.count (2 * u + 1) (2 * v + 1) 2 * (u * v + (u + v) + 1) =
      2 * (Facets.weightedCentral u * Facets.weightedCentral v) * (2 * (u * v) + (u + v) + 3) by
    calc
      _ = ((u + 1) * (v + 1)) * Facets.count (2 * u + 1) (2 * v + 1) 2 := by ring
      _ = _ := by rw [h]; ring)

theorem Facets.odd_pair_two_step (u v : ℕ) (huv : u ≤ v) :
    Facets.count (2 * u + 1) (2 * (v + 1) + 1) 2 ≤
      Facets.count (2 * (u + 1) + 1) (2 * v + 1) 2 := by
  have hleft := Facets.odd_pair_two_rational u (v + 1)
  have hright := Facets.odd_pair_two_rational (u + 1) v
  have hg : (Facets.weightedCentral u : ℚ) * (Facets.weightedCentral (v + 1) : ℚ) ≤
      (Facets.weightedCentral (u + 1) : ℚ) * (Facets.weightedCentral v : ℚ) := by
    exact_mod_cast Facets.weightedCentral_balance u v huv
  have hq : (u : ℚ) * ((v + 1 : ℕ) : ℚ) ≤ ((u + 1 : ℕ) : ℚ) * v := by
    push_cast
    have h : (u : ℚ) ≤ v := by exact_mod_cast huv
    nlinarith
  have hs : (u : ℚ) + ((v + 1 : ℕ) : ℚ) = ((u + 1 : ℕ) : ℚ) + v := by push_cast; ring
  have ht : (1 : ℚ) ≤ (u : ℚ) + ((v + 1 : ℕ) : ℚ) := by
    push_cast
    have hu : (0 : ℚ) ≤ u := by positivity
    have hv : (0 : ℚ) ≤ v := by positivity
    linarith
  have hf := Facets.oddCorrection_mono _ _ _ ht (by positivity) hq
  rw [hs] at hleft hf
  have hpos : 0 ≤ Facets.oddCorrection (((u + 1 : ℕ) : ℚ) + v) ((u : ℚ) * ((v + 1 : ℕ) : ℚ)) := by
    unfold Facets.oddCorrection
    positivity
  have hb : (Facets.count (2 * u + 1) (2 * (v + 1) + 1) 2 : ℚ) ≤
      (Facets.count (2 * (u + 1) + 1) (2 * v + 1) 2 : ℚ) := by
    rw [hleft, hright]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hg (by norm_num)) hf hpos (by positivity)
  exact_mod_cast hb

theorem Facets.odd_pair_two_balanced_ordered (u v : ℕ) (h : u ≤ v) :
    Facets.count (2 * u + 1) (2 * v + 1) 2 ≤
      Facets.count (2 * ((u + v) / 2) + 1) (2 * ((u + v + 1) / 2) + 1) 2 := by
  suffices hmain : ∀ d u v : ℕ, v - u = d → u ≤ v →
      Facets.count (2 * u + 1) (2 * v + 1) 2 ≤
        Facets.count (2 * ((u + v) / 2) + 1) (2 * ((u + v + 1) / 2) + 1) 2 from
    hmain (v - u) u v rfl h
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro u v hd huv
    by_cases hclose : v ≤ u + 1
    · have hl : (u + v) / 2 = u := by omega
      have hr : (u + v + 1) / 2 = v := by omega
      rw [hl, hr]
    · have hs : u + 1 ≤ v - 1 := by omega
      have hstep := Facets.odd_pair_two_step u (v - 1) (by omega)
      rw [show v - 1 + 1 = v by omega] at hstep
      have hrest := ih (v - 1 - (u + 1)) (by omega) (u + 1) (v - 1) rfl hs
      rw [show u + 1 + (v - 1) = u + v by omega] at hrest
      exact hstep.trans hrest

theorem Facets.odd_pair_two_balanced (u v : ℕ) :
    Facets.count (2 * u + 1) (2 * v + 1) 2 ≤
      Facets.count (2 * ((u + v) / 2) + 1) (2 * ((u + v + 1) / 2) + 1) 2 := by
  rcases le_total u v with h | h
  · exact Facets.odd_pair_two_balanced_ordered u v h
  · rw [Facets.count_swap_left (2 * u + 1)]
    simpa only [Nat.add_comm v u] using Facets.odd_pair_two_balanced_ordered v u h
