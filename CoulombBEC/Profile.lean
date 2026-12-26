module

public import CoulombBEC.Definitions

/-!
# Plasma units and the occupation profile

The value at radius zero is a convention for sums that exclude the constant
mode. No formula with division by zero is used to infer its physical occupation.
-/

@[expose] public section
noncomputable section
open Real

namespace CoulombBEC

/-- An integrable majorant in three dimensions. -/
def envelope (r : ℝ) : ℝ := 1 / (r ^ 2 * plasma r)

theorem plasma_sq (r : ℝ) : plasma r ^ 2 = 1 + r ^ 4 := Real.sq_sqrt (by positivity)

theorem one_le_plasma (r : ℝ) : 1 ≤ plasma r :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (r ^ 2)])

theorem plasma_pos (r : ℝ) : 0 < plasma r := lt_of_lt_of_le zero_lt_one (one_le_plasma r)

theorem plasma_gt_sq (r : ℝ) : r ^ 2 < plasma r := by
  by_contra! h
  nlinarith [plasma_sq r, sq_le_sq' (by linarith [plasma_pos r, sq_nonneg r]) h]

theorem plasma_factor (r : ℝ) : (plasma r - r ^ 2) * (plasma r + r ^ 2) = 1 := by
  nlinarith [plasma_sq r]

theorem plasma_diff_le (r : ℝ) : plasma r - r ^ 2 ≤ 1 / plasma r := by
  rw [le_div_iff₀ (plasma_pos r)]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg r))
    (sub_nonneg.mpr (plasma_gt_sq r).le)).trans_eq (plasma_factor r)

theorem plasma_continuous : Continuous plasma := by unfold plasma; fun_prop

@[simp] theorem bog_zero : bog 0 = 0 := by simp [bog]
@[simp] theorem envelope_zero : envelope 0 = 0 := by simp [envelope]

theorem bog_nonneg (r : ℝ) : 0 ≤ bog r := by
  unfold bog
  have := plasma_pos r
  positivity

theorem envelope_nonneg (r : ℝ) : 0 ≤ envelope r := by
  unfold envelope
  have := plasma_pos r
  positivity

theorem bog_eq {r : ℝ} (hr : r ≠ 0) :
    bog r = ((r ^ 2 + 1 / (2 * r ^ 2)) / plasma r - 1) / 2 := by
  have hp := plasma_pos r
  unfold bog
  field_simp
  nlinarith [plasma_sq r]

theorem radial_bog {r : ℝ} (hr : r ≠ 0) :
    r ^ 2 * bog r = (plasma r - r ^ 2) / 2 - 1 / (4 * plasma r) := by
  rw [bog_eq hr]
  have hp := plasma_pos r
  field_simp
  nlinarith [plasma_sq r]

theorem weighted_bog_le (r : ℝ) : (1 + r ^ 2) * bog r ≤ envelope r := by
  by_cases hr : r = 0
  · simp [hr]
  have h0 := plasma_gt_sq r
  have h1 := one_le_plasma r
  have h2 : plasma r - r ^ 2 ≤ 1 :=
    (plasma_diff_le r).trans (div_le_one_of_le₀ h1 (plasma_pos r).le)
  have h3 : (1 + r ^ 2) * (plasma r - r ^ 2) ≤ 1 := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (add_le_add_left h1 _) (by linarith)).trans_eq
      (plasma_factor r)
  have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ plasma r - r ^ 2 by linarith)
  have hp := plasma_pos r
  unfold bog envelope
  have hsq := sq_pos_of_ne_zero hr
  field_simp
  exact div_le_div_of_nonneg_right (by linarith) hsq.le

theorem bog_le (r : ℝ) : bog r ≤ envelope r := by
  apply le_trans _ (weighted_bog_le r)
  exact le_mul_of_one_le_left (bog_nonneg r) (le_add_of_nonneg_right (sq_nonneg r))

theorem bog_continuousAt {r : ℝ} (hr : r ≠ 0) : ContinuousAt bog r := by
  have := plasma_pos r
  unfold bog plasma
  fun_prop (disch := positivity)

theorem bog_measurable : Measurable bog := by unfold bog plasma; fun_prop

theorem envelope_measurable : Measurable envelope := by unfold envelope plasma; fun_prop

theorem depletionConstant_pos : 0 < depletionConstant := by
  unfold depletionConstant
  have h := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 4 by norm_num)
  positivity

end CoulombBEC
