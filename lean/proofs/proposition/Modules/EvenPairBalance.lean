import CentralRecurrence

def Facets.evenPairWeight (u v : ℕ) : ℕ :=
  (2 * u * v + 1) * Facets.central u * Facets.central v

theorem Facets.evenPairWeight_comm (u v : ℕ) :
    Facets.evenPairWeight u v = Facets.evenPairWeight v u := by
  unfold Facets.evenPairWeight
  ring

theorem Facets.evenPairWeight_step (u v : ℕ) (h : u ≤ v) :
    Facets.evenPairWeight u (v + 1) ≤ Facets.evenPairWeight (u + 1) v := by
  let L := (2 * u * (v + 1) + 1) * (u + 1) * (2 * v + 1)
  let R := (2 * (u + 1) * v + 1) * (v + 1) * (2 * u + 1)
  have hgain : L + (v - u) * (2 * u * (v + 1) + 2 * v + 1) = R := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    dsimp [L, R]
    rw [Nat.add_sub_cancel_left]
    ring
  have hcoeff : L ≤ R := Nat.le.intro hgain
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (u + 1) * (v + 1) by positivity)
  calc
    _ = 2 * L * (Facets.central u * Facets.central v) := by
      unfold Facets.evenPairWeight
      calc
        _ = (2 * u * (v + 1) + 1) * (u + 1) *
            ((v + 1) * Facets.central (v + 1)) * Facets.central u := by ring
        _ = _ := by rw [Facets.central_recurrence]; dsimp [L]; ring
    _ ≤ 2 * R * (Facets.central u * Facets.central v) := by gcongr
    _ = _ := by
      unfold Facets.evenPairWeight
      symm
      calc
        _ = (2 * (u + 1) * v + 1) * (v + 1) *
            ((u + 1) * Facets.central (u + 1)) * Facets.central v := by ring
        _ = _ := by rw [Facets.central_recurrence]; dsimp [R]; ring

theorem Facets.evenPairWeight_balanced_ordered (u v : ℕ) (h : u ≤ v) :
    Facets.evenPairWeight u v ≤
      Facets.evenPairWeight ((u + v) / 2) ((u + v + 1) / 2) := by
  suffices hmain : ∀ d u v : ℕ, v - u = d → u ≤ v →
      Facets.evenPairWeight u v ≤
        Facets.evenPairWeight ((u + v) / 2) ((u + v + 1) / 2) from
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
      have hstep : Facets.evenPairWeight u v ≤ Facets.evenPairWeight (u + 1) (v - 1) := by
        have he := Facets.evenPairWeight_step u (v - 1) (by omega)
        rwa [show v - 1 + 1 = v by omega] at he
      have hrest := ih (v - 1 - (u + 1)) (by omega) (u + 1) (v - 1) rfl hs
      rw [show u + 1 + (v - 1) = u + v by omega] at hrest
      exact hstep.trans hrest
