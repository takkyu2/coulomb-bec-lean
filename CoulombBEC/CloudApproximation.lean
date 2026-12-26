module

public import CoulombBEC.CloudChart
public import CoulombBEC.PairLaw

/-!
# Uniform Fourier approximation and ordering for a softened point charge
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real
variable {b : Box} {ℓ R : ℝ}

def softSymbol (ℓ R : ℝ) (p : Wave) := green ℓ p * smearSymbol ℓ R p

theorem softSymbol_le (hl : 0 < ℓ) (hr : 0 < R) (hs : R < ℓ/2) (p : Wave) :
    |softSymbol ℓ R p| ≤ green ℓ p := by
  have hc := smear_pdf hl hr hs
  have he := siteCoeff_bound (U:=fun z ↦ (cloudPDF ℓ R z:ℂ)) p
  simp only [cloudPDF_coeff hl hr hs,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hc.nn _),
    hc.mass] at he
  rw [softSymbol,abs_mul,abs_of_nonneg (green_nonneg ..)]
  exact mul_le_of_le_one_right (green_nonneg ..) he

theorem soft_kernel (hl : 1 < b.side/2) (hr : 0 < R) (hs : R < b.side/2) :
    SiteKernel b (cloudAt b.side R) (softSymbol b.side R) := by
  have hb := b.side_pos
  refine ⟨?_,fun p ↦ ?_,1,fun q ↦ by rw [one_mul]; exact softSymbol_le hb hr hs q⟩
  · exact (Complex.continuous_ofReal.comp (siteConv_cont (greenKernel_int hb hl)
      (cloudPDF_cont hr b.side))).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [cloudAt_fourier hl hr hs,siteSeries_coeff (cloud_rapid hb hr).sum]
  rfl

theorem neutralMass_bound (hr : 0 < R) :
    neutralMass R ≤ profileSup smearProfile * R^2 / 2 := by
  let ℓ := 4*R
  have hl : 0 < ℓ := by unfold ℓ; positivity
  have hs : R < ℓ/2 := by unfold ℓ; linarith
  have hi := integral_mono ((loss_lp hl hr hs).integrable (by norm_num))
    ((ballKernel_int hl hr hs 1).const_mul (profileSup smearProfile / (4*π)))
    (fun z ↦ loss_finite hr (radius_nn hl z))
  rw [loss_integral hl hr hs,integral_const_mul,ballKernel_integral hl hr hs,ballMass] at hi
  apply (div_le_div_iff_of_pos_right (pow_pos hl 3)).mp
  refine hi.trans_eq ?_
  norm_num
  field_simp

theorem softSymbol_diff (hl : 0 < ℓ) (hr : 0 < R) (hs : R < ℓ/2) (p : Wave) :
    |green ℓ p - softSymbol ℓ R p| ≤ 2*neutralMass R := by
  have ht := (loss_lp hl hr hs).integrable (by norm_num)
  have h₀ (z) : 0 ≤ lossKernel ℓ R z := loss_nn hr (radius_nn hl z)
  have he := siteCoeff_bound (U:=fun z ↦ (neutralLoss ℓ R z:ℂ)) p
  rw [neutral_coeff hl hr hs,Complex.norm_real,Real.norm_eq_abs,abs_div,
    abs_of_pos (pow_pos hl 3)] at he
  have ha : (∫ z, ‖(neutralLoss ℓ R z:ℂ)‖) ≤ 2 * (∫ z, lossKernel ℓ R z) := by
    have hz : 0 ≤ ∫ z, lossKernel ℓ R z := integral_nonneg h₀
    have hu := ht.sub (integrable_const (μ:=volume) (∫ z, lossKernel ℓ R z))
    simp only [Complex.norm_real,Real.norm_eq_abs]
    refine (integral_mono hu.abs (ht.add (integrable_const (∫ z, lossKernel ℓ R z)))
      (fun z ↦ ?_)).trans_eq ?_
    · simpa only [abs_of_nonneg (h₀ z),abs_of_nonneg hz,Pi.add_apply,Pi.sub_apply] using
        abs_sub (lossKernel ℓ R z) (∫ z, lossKernel ℓ R z)
    rw [integral_add' ht (integrable_const _),integral_const]
    simp [two_mul]
  rw [loss_integral hl hr hs,← mul_div_assoc] at ha
  rw [softSymbol,← mul_one_sub]
  exact (div_le_div_iff_of_pos_right (pow_pos hl 3)).mp (he.trans ha)

end CoulombBEC
