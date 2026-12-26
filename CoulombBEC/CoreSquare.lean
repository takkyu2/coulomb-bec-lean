module

public import CoulombBEC.CappedGreen
public import CoulombBEC.WalkSmoothing

/-!
# Uniform spatial square bounds for the cutoff Coulomb core
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real
open scoped BigOperators

variable {ℓ ρ : ℝ}

theorem positive_radius_ae (hl : 0 < ℓ) : ∀ᵐ z : Site, 0 < siteRadius ℓ z := by
  have hi := site_radial hl (fun r ↦ if r = 0 then (1:ℝ) else 0)
    (fun r hr ↦ ite_eq_right (by linarith))
  have he (r : ℝ) : r^2 * (if r = 0 then (1:ℝ) else 0) = 0 := by split <;> simp_all
  simp only [radius_eq_zero hl,he,integral_zero,mul_zero] at hi
  have hh : (volume : Measure Site).real {0} = 0 :=
    (integral_indicator_one (μ := volume) (measurableSet_singleton (0:Site))).symm.trans (by
      simpa [Set.indicator] using hi)
  have hz : ∀ᵐ z : Site, z ≠ 0 := by
    simpa [ae_iff] using (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hh
  exact hz.mono fun z h ↦ lt_of_le_of_ne (radius_nn hl z) fun e ↦ h ((radius_eq_zero hl).mp e.symm)

theorem cap_square (hl : 1 < ℓ/2) (hr : 0 < ρ) :
    ℓ^3 * (∫ z, (cappedCore ℓ ρ z)^2) ≤ 1 := by
  have hp : 0 < ℓ := by linarith
  have hh : ∀ᵐ z : Site, (cappedCore ℓ ρ z)^2 ≤ ballKernel ℓ 1 0 z / (4*π)^2 := by
    filter_upwards [positive_radius_ae hp] with z hz
    rw [← ballKernel_sq,← div_pow]
    refine pow_le_pow_left₀ (cappedCore_nn hp ρ z) (le_trans ?_ (siteCore_le hp zero_lt_one z)) _
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_left unitCore.nonneg hz (le_max_right ρ _)) (by positivity)
  have hi := integral_mono_ae (cont_int ((cappedCore_cont ℓ hr).pow 2))
    ((ballKernel_int hp zero_lt_one hl 0).div_const ((4*π)^2)) hh
  rw [integral_div,ballKernel_integral hp zero_lt_one hl 0,ballMass] at hi
  refine (mul_le_mul_of_nonneg_left hi (pow_pos hp _).le).trans ?_
  norm_num
  field_simp
  linarith only [pi_gt_three]

theorem cap_grid_square (hl : 1 < ℓ/2) (hr : 0 < ρ) :
    ∀ᶠ m : ℕ+ in atTop, ∀ z : Cell m.val, SpatialBound ℓ 2
      (fun a ↦ cappedCore ℓ ρ (meshSite (a-z))) := by
  have hp : 0 < ℓ := by linarith
  have hc : Continuous (fun w : Site × Site ↦ (cappedCore ℓ ρ w.2)^2) :=
    ((cappedCore_cont ℓ hr).pow 2).comp continuous_snd
  filter_upwards [site_quadrature hc (inv_pos.mpr (pow_pos hp 3))] with m hm z
  have he : (𝔼 a : Cell m.val, (cappedCore ℓ ρ (meshSite (a-z)))^2) =
      𝔼 a : Cell m.val, (cappedCore ℓ ρ (meshSite a))^2 :=
    Fintype.expect_equiv (Equiv.subRight z) _ _ (fun _ ↦ rfl)
  simp only [SpatialBound,he]
  have hu := mul_le_mul_of_nonneg_left (abs_le.mp (hm 0)).2 (pow_pos hp 3).le
  rw [mul_inv_cancel₀ (pow_pos hp 3).ne'] at hu
  linarith only [cap_square hl hr,hu]

end CoulombBEC
