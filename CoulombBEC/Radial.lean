module

public import CoulombBEC.Profile

/-!
# The radial integral without a beta-integral substitution

Fubini applied to x exp(-x⁴-(xy)⁴) computes ∫ dr / √(1+r⁴).
A primitive with zero values at both endpoints gives the depletion integral.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Set Topology

namespace CoulombBEC

private theorem quartic_exp :
    ∫ x : ℝ in Ioi 0, exp (-(x ^ 4)) = Gamma (1 / 4) / 4 := by
  have h := integral_rpow_mul_exp_neg_rpow (p := 4) (q := 0) (by norm_num) (by norm_num)
  simp only [rpow_zero, one_mul, zero_add, show (4 : ℝ) = (↑(4 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast] at h
  rw [h]
  norm_num
  ring

private def joint (x y : ℝ) := x * exp (-(x ^ 4) - (x * y) ^ 4)

private theorem joint_y {x : ℝ} (hx : 0 < x) :
    ∫ y in Ioi 0, joint x y = exp (-(x ^ 4)) * (Gamma (1 / 4) / 4) := by
  simp only [joint, sub_eq_add_neg, exp_add, integral_const_mul]
  rw [integral_comp_mul_left_Ioi (fun t : ℝ ↦ exp (-(t ^ 4))) 0 hx, mul_zero, quartic_exp,
    smul_eq_mul]
  field_simp

private theorem joint_x (y : ℝ) :
    ∫ x in Ioi 0, joint x y = (√π / 4) * (1 / plasma y) := by
  have hp : 0 < 1 + y ^ 4 := by positivity
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 4) (q := 1)
    (by norm_num) (by norm_num) hp
  rw [show (-(1 + 1) / 4 : ℝ) = -(1 / 2 : ℝ) by norm_num,
    show ((1 + 1) / 4 : ℝ) = 1 / 2 by norm_num, Gamma_one_half_eq,
    rpow_neg hp.le, ← sqrt_eq_rpow] at h
  calc
    _ = ∫ x : ℝ in Ioi 0, x ^ (1 : ℝ) * exp (-(1 + y ^ 4) * x ^ (4 : ℝ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [rpow_one, show (4 : ℝ) = (↑(4 : ℕ) : ℝ) by norm_num, rpow_natCast]
      unfold joint
      congr 2
      ring
    _ = _ := by rw [h]; unfold plasma; ring

private theorem quartic_pos : 0 < Gamma (1 / 4) / 4 :=
  div_pos (Gamma_pos_of_pos (by norm_num)) (by norm_num)

private theorem joint_integrable :
    Integrable (Function.uncurry joint)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have hm : Continuous (Function.uncurry joint) := by unfold Function.uncurry joint; fun_prop
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    exact Integrable.of_integral_ne_zero
      ((joint_y hx).trans_ne (mul_pos (exp_pos _) quartic_pos).ne')
  · have hq : IntegrableOn (fun x : ℝ ↦ exp (-(x ^ 4))) (Ioi 0) :=
      Integrable.of_integral_ne_zero (quartic_exp.trans_ne quartic_pos.ne')
    refine (hq.integrable.mul_const (Gamma (1 / 4) / 4)).congr ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    change exp (-(x ^ 4)) * _ = ∫ y in Ioi 0, ‖joint x y‖
    rw [← joint_y hx]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    unfold joint
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_of_lt hx) (exp_pos _).le)]

theorem inverse_plasma_integral :
    ∫ r : ℝ in Ioi 0, 1 / plasma r = Gamma (1 / 4) ^ 2 / (4 * √π) := by
  have h := integral_integral_swap (f := joint) joint_integrable
  have hy : ∫ x in Ioi 0, ∫ y in Ioi 0, joint x y = (Gamma (1 / 4) / 4) ^ 2 := by
    calc
      _ = ∫ x : ℝ in Ioi 0, exp (-(x ^ 4)) * (Gamma (1 / 4) / 4) :=
        setIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ joint_y hx)
      _ = _ := by rw [integral_mul_const, quartic_exp, sq]
  rw [hy] at h
  simp_rw [joint_x, integral_const_mul] at h
  have hp : 0 < √π := by positivity
  field_simp
  linarith

theorem inverse_plasma_integrable :
    IntegrableOn (fun r : ℝ ↦ 1 / plasma r) (Ioi 0) := by
  refine Integrable.of_integral_ne_zero (inverse_plasma_integral.trans_ne ?_)
  have := Gamma_pos_of_pos (show (0 : ℝ) < 1 / 4 by norm_num)
  positivity

private theorem boundary_derivative (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x * (plasma x - x ^ 2))
      (3 * (plasma r - r ^ 2) - 2 / plasma r) r := by
  have hd : HasDerivAt plasma ((4 * r ^ 3) / (2 * plasma r)) r := by
    have h := (((hasDerivAt_id' r).pow 4).const_add 1).sqrt (by dsimp; positivity)
    unfold plasma
    simpa only [Nat.cast_ofNat, Nat.reduceSub, mul_one, Pi.pow_apply] using h
  convert (hasDerivAt_id' r).mul (hd.sub ((hasDerivAt_id' r).pow 2)) using 1
  have hp := plasma_pos r
  norm_num
  field_simp
  nlinarith [plasma_sq r]

private theorem boundary_tends :
    Tendsto (fun r : ℝ ↦ r * (plasma r - r ^ 2)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (tendsto_const_nhds.div_atTop (a := (1 : ℝ)) tendsto_id) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact mul_nonneg hr.le (sub_nonneg.mpr (plasma_gt_sq r).le)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    change r * (plasma r - r ^ 2) ≤ 1 / r
    apply le_trans (mul_le_mul_of_nonneg_left (plasma_diff_le r) hr.le)
    have := plasma_pos r
    field_simp
    exact (plasma_gt_sq r).le

theorem radial_integral :
    ∫ r : ℝ in Ioi 0, r ^ 2 * bog r = Gamma (1 / 4) ^ 2 / (48 * √π) := by
  have hint : IntegrableOn (fun r : ℝ ↦ plasma r - r ^ 2) (Ioi 0) := by
    refine inverse_plasma_integrable.mono' ((plasma_continuous.sub
      (continuous_id.pow 2)).aestronglyMeasurable) ?_
    filter_upwards with r
    change ‖plasma r - r ^ 2‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr (plasma_gt_sq r))]
    exact plasma_diff_le r
  have hint' : IntegrableOn (fun r : ℝ ↦ 3 * (plasma r - r ^ 2) - 2 / plasma r) (Ioi 0) := by
    convert (hint.integrable.const_mul 3).sub (inverse_plasma_integrable.integrable.const_mul 2)
      using 1
    simp [IntegrableOn, div_eq_mul_inv, Pi.sub_def]
  have h := integral_Ioi_of_hasDerivAt_of_tendsto
    (f := fun r : ℝ ↦ r * (plasma r - r ^ 2))
    ((continuous_id.mul (plasma_continuous.sub (continuous_id.pow 2))).continuousWithinAt)
    (fun r _ ↦ boundary_derivative r) hint' boundary_tends
  rw [zero_mul, sub_zero] at h
  calc
    _ = ∫ r : ℝ in Ioi 0,
        (3 * (plasma r - r ^ 2) - 2 / plasma r) / 6 + (1 / plasma r) / 12 := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      rw [radial_bog (ne_of_gt hr)]
      ring
    _ = _ := by
      rw [integral_add (hint'.integrable.div_const 6) (inverse_plasma_integrable.integrable.div_const 12),
        integral_div, h, integral_div, inverse_plasma_integral]
      ring

theorem radial_space (F : ℝ → ℝ) :
    (∫ x : Space, F ‖x‖) = 4 * π * ∫ r : ℝ in Ioi 0, r ^ 2 * F r := by
  rw [integral_fun_norm_addHaar volume F, Measure.real, EuclideanSpace.volume_ball_fin_three]
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.reduceSub, smul_eq_mul,
    ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ π * 4 / 3),
    nsmul_eq_mul, Nat.cast_ofNat]
  ring

theorem envelope_integrable : Integrable (fun x : Space ↦ envelope ‖x‖) volume := by
  rw [integrable_fun_norm_addHaar volume (f := envelope)]
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.reduceSub, smul_eq_mul]
  refine inverse_plasma_integrable.congr_fun ?_ measurableSet_Ioi
  intro r hr
  change 1 / plasma r = r ^ 2 * envelope r
  have hr' : 0 < r := hr
  have := plasma_pos r
  unfold envelope
  field_simp

theorem envelope_integral :
    (∫ x : Space, envelope ‖x‖) = 4 * π * (Gamma (1 / 4) ^ 2 / (4 * √π)) := by
  rw [radial_space, ← inverse_plasma_integral]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hr' : 0 < r := hr
  have := plasma_pos r
  unfold envelope
  field_simp

/-- The full continuum constant with the Fourier normalization (2π)⁻³. -/
theorem continuum_depletion :
    (∫ x : Space, bog ‖x‖) / (2 * π) ^ 3 = depletionConstant := by
  rw [radial_space, radial_integral, depletionConstant,
    show (5 / 2 : ℝ) = (↑(2 : ℕ) : ℝ) + 1 / 2 by norm_num,
    Real.rpow_add pi_pos, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  field_simp
  ring

end CoulombBEC
