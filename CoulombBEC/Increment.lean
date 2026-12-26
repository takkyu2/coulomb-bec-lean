module

public import CoulombBEC.Foldy

/-!
# Coupling increments uniform in the canonical box
-/

@[expose] public section
noncomputable section
open Real Finset

namespace CoulombBEC

variable {g t h r ℓ : ℝ}

theorem point_increment (hg : 0 < g) (hh : 0 ≤ h) (ht : 0 < t) :
    zeroPoint g t - zeroPoint h t - (g - h) * slope g t =
      (g - h) ^ 2 / (4 * dispersion g t * (dispersion g t + dispersion h t) ^ 2) := by
  have he := dispersion_pos hg t
  have hf : 0 ≤ dispersion h t := sqrt_nonneg _
  have hx : g - h = (dispersion g t - dispersion h t) * (dispersion g t + dispersion h t) := by
    linarith [dispersion_sq hg.le t, dispersion_sq hh t]
  rw [zeroPoint, zeroPoint, ite_eq_right ht.ne', ite_eq_right ht.ne', slope]
  calc
    _ = (dispersion g t - dispersion h t) / 2 - (g - h) / (4 * dispersion g t) := by
      field_simp
      ring
    _ = _ := by
      rw [hx]
      field_simp
      ring

theorem increment_le (hr : 0 < r) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    zeroPoint (r ^ 4) t - zeroPoint h t - (r ^ 4 - h) * slope (r ^ 4) t ≤
      ((r ^ 4 - h) ^ 2 / r ^ 6) * (1 / ((t / r ^ 2) * dispersion 1 (t / r ^ 2))) := by
  rcases ht.eq_or_lt with h0 | ht'
  · simp [← h0, zeroPoint, slope]
  rw [point_increment (pow_pos hr 4) hh ht', dispersion_scale hr, div_mul_div_comm, mul_one]
  have ht'' := div_pos ht' (sq_pos_of_pos hr)
  have hp := dispersion_pos one_pos (t / r ^ 2)
  have hf : 0 ≤ dispersion h t := sqrt_nonneg _
  refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
  let d := dispersion 1 (t / r ^ 2)
  have hd : t / r ^ 2 ≤ 4 * d ^ 2 := by
    unfold d
    rw [dispersion_sq zero_le_one]
    nlinarith [sq_nonneg (t / r ^ 2 - 1)]
  calc
    _ ≤ r ^ 6 * (4 * d ^ 2 * d) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hd hp.le) (by positivity)
    _ = 4 * (r ^ 2 * d) * (r ^ 2 * d) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_pos (sq_pos_of_pos hr) hp).le (le_add_of_nonneg_right hf) 2)
      (by unfold d; positivity)

theorem fourth_root (hg : 0 < g) : ∃ r : ℝ, 0 < r ∧ r ^ 4 = g := by
  refine ⟨√√g, by positivity, ?_⟩
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_sqrt (by positivity), sq_sqrt hg.le]

theorem zeroPoint_sum_nonneg (hℓ : 0 < ℓ) (hg : 0 ≤ g) :
    Summable (fun q ↦ zeroPoint g (energy ℓ q)) := by
  rcases hg.eq_or_lt with h | hp
  · simp [← h, fun q ↦ zeroPoint_zero (energy_nonneg ℓ q)]
  obtain ⟨r, hr, rfl⟩ := fourth_root hp
  exact zeroPoint_summable hℓ hr

theorem foldy_increment (hℓ : 0 < ℓ) (hr : 0 < r) (hh : 0 ≤ h) :
    foldy ℓ (r ^ 4) - foldy ℓ h - (r ^ 4 - h) * tangent ℓ (r ^ 4) ≤
      (r ^ 4 - h) ^ 2 / r ^ 3 * (ℓ ^ 3 * shellConstant) := by
  have hF := zeroPoint_summable hℓ hr
  have hG := zeroPoint_sum_nonneg hℓ hh
  have hT := (slope_summable hℓ hr).mul_left (r ^ 4 - h)
  have hE := lattice_envelope (mul_pos hr hℓ)
  unfold foldy tangent
  rw [← tsum_mul_left, ← hF.tsum_sub hG, ← (hF.sub hG).tsum_sub hT]
  refine le_trans ((hF.sub hG).sub hT |>.tsum_le_tsum ?_
    (hE.1.mul_left ((r ^ 4 - h) ^ 2 / r ^ 6))) ?_
  · intro q
    rw [← dispersion_one, energy_rescale ℓ hr]
    exact increment_le hr hh (energy_nonneg _ _)
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left hE.2 (by positivity : 0 ≤ (r ^ 4 - h) ^ 2 / r ^ 6)).trans_eq ?_
  field_simp

end CoulombBEC
