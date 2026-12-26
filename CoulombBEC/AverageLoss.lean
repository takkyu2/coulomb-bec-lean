module

public import CoulombBEC.ProbabilityKernel

/-!
# Testing the local Coulomb identity against a continuous probability kernel
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

attribute [local instance] site_neg_invariant
variable {U V : Site → ℝ} {ℓ R : ℝ} {b : Box}

theorem SiteKernel.test_loss (hu : SiteKernel b U (green b.side))
    (hr : 0 < R) (hs : R < b.side/2) (hv : SitePDF V) (x : Site) :
    siteConv U V x - siteConv (siteConv U V) (cloudPDF b.side R) x =
      siteConv (lossKernel b.side R) V x - neutralMass R / b.volume := by
  have hi := hu.real_lp.integrable (by norm_num)
  have hk := (loss_lp b.side_pos hr hs).integrable (by norm_num)
  have hc := cloudPDF_cont hr b.side
  have hg := cont_int (μ:=volume) (siteConv_cont hi hc)
  rw [siteConv_order hi hv.cont hc,← hv.const (neutralMass R / b.volume) x]
  unfold siteConv
  erw [← integral_sub (hv.transfer x hi) (hv.transfer x hg),
    ← integral_sub (hv.transfer x hk) (hv.transfer x (integrable_const _))]
  apply integral_congr_ae
  filter_upwards [hu.redistribute hr hs] with z hz
  simp only [neutralLoss,loss_integral b.side_pos hr hs] at hz
  change U z * V (x-z) - siteConv U (cloudPDF b.side R) z * V (x-z) = _
  rw [hz,Box.volume]
  ring

theorem SiteKernel.point_gain (hu : SiteKernel b U (green b.side))
    (hr : 0 < R) (hs : R < b.side/2) :
    ∀ᵐ x, siteConv U (cloudPDF b.side R) x = U x -
      lossKernel b.side R x + neutralMass R / b.volume := by
  filter_upwards [hu.redistribute hr hs] with x hx
  simp only [neutralLoss,loss_integral b.side_pos hr hs] at hx
  unfold Box.volume
  linarith only [hx]

theorem SiteKernel.average_gain (hu : SiteKernel b U (green b.side))
    (hr : 0 < R) (hs : R < b.side/2) (hv : SitePDF V) (x : Site) :
    siteConv (siteConv U V) (cloudPDF b.side R) x ≤
      siteConv U V x + neutralMass R / b.volume := by
  have hz : 0 ≤ siteConv (lossKernel b.side R) V x :=
    integral_nonneg fun z ↦ mul_nonneg (loss_nn hr (radius_nn b.side_pos z)) (hv.nn _)
  linarith only [hz,hu.test_loss hr hs hv x]

theorem loss_average (hl : 0 < ℓ) (hr : 0 < R) (hs : R < ℓ/2) (x : Site) :
    siteConv (lossKernel ℓ R) (cloudPDF ℓ 1) x ≤ cloudHeight 1 * neutralMass R := by
  have hu := (loss_lp hl hr hs).integrable (by norm_num)
  have hc : Continuous (fun z ↦ cloudPDF ℓ 1 (x-z)) :=
    (cloudPDF_cont zero_lt_one ℓ).comp (continuous_const.sub continuous_id)
  have ht (z) : lossKernel ℓ R z * cloudPDF ℓ 1 (x-z) ≤
      lossKernel ℓ R z * (ℓ^3*cloudHeight 1) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (smear_bounds zero_lt_one ℓ _).2
      (pow_pos hl _).le) (loss_nn hr (radius_nn hl z))
  refine le_trans (integral_mono (int_times_cont hu hc) (hu.mul_const _) ht) ?_
  rw [integral_mul_const,loss_integral hl hr hs]
  apply le_of_eq
  field_simp

theorem loss_average_zero (hl : 0 < ℓ) (hr : 0 < R) {x : Site} (hx : R+1 ≤ siteRadius ℓ x) :
    siteConv (lossKernel ℓ R) (cloudPDF ℓ 1) x = 0 := by
  have he (z : Site) : lossKernel ℓ R z * cloudPDF ℓ 1 (x-z) = 0 := by
    rcases le_or_gt R (siteRadius ℓ z) with h|h
    · rw [lossKernel,lossFar hr h,zero_mul]
    have ht := siteRadius_add hl (x-z) z
    rw [sub_add_cancel] at ht
    rw [cloudPDF,smearKernel,smearRad_far zero_lt_one (by linarith),mul_zero,mul_zero]
  simp only [siteConv,he,integral_zero]

end CoulombBEC
