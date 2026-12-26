module

public import CoulombBEC.Clearance
public import CoulombBEC.SoftOrder
public import CoulombBEC.GreenAverage

/-!
# Capping the singular core below a prescribed physical distance
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

def cappedCore (ℓ ρ : ℝ) (z : Site) :=
  cutProfile 1 (siteRadius ℓ z) / max ρ (siteRadius ℓ z) / (4*π)

def cappedGreen (ℓ ρ : ℝ) (z : Site) :=
  cappedCore ℓ ρ z - (∫ x, siteCore ℓ 1 x) + longKernel ℓ 1 z

def cappedEnergy (b : Box) (ρ : ℝ) := pairPotential b (cappedGreen b.side ρ)

variable {ℓ ρ : ℝ} {b : Box} {z : Site}

theorem cappedCore_cont (ℓ : ℝ) (hr : 0 < ρ) : Continuous (cappedCore ℓ ρ) :=
  (((cut_flat zero_lt_one).smooth.continuous.comp (siteRadius_cont ℓ)).div
    (continuous_const.max (siteRadius_cont ℓ))
    (fun _ ↦ ne_of_gt (hr.trans_le (le_max_left _ _)))).div_const _

theorem cappedGreen_cont (hl : 0 < ℓ) (hr : 0 < ρ) : Continuous (cappedGreen ℓ ρ) :=
  ((cappedCore_cont ℓ hr).sub continuous_const).add (Complex.continuous_re.comp
    (siteSeries_cont ((longSymbol_sum hl zero_lt_one).div_const _)))

theorem cappedEnergy_cont (b : Box) (hr : 0 < ρ) : Continuous (cappedEnergy b ρ) :=
  continuous_const.mul (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    (cappedGreen_cont b.side_pos hr).comp ((continuous_site i).sub (continuous_site j)))

theorem cappedCore_nn (hl : 0 < ℓ) (ρ : ℝ) (z : Site) : 0 ≤ cappedCore ℓ ρ z :=
  div_nonneg (div_nonneg unitCore.nonneg (le_max_of_le_right (radius_nn hl z))) (by positivity)

theorem cappedGreen_match (h : ρ ≤ siteRadius ℓ z) :
    cappedGreen ℓ ρ z = greenKernel ℓ 1 z := by
  unfold cappedGreen cappedCore
  rw [max_eq_right h]
  rfl

theorem cappedGreen_even (hl : 0 < ℓ) (ρ : ℝ) (z : Site) :
    cappedGreen ℓ ρ (-z) = cappedGreen ℓ ρ z := by
  have he := greenKernel_even hl zero_lt_one z
  simp only [greenKernel,centeredCore,siteCore,siteRadius_neg] at he
  simp only [cappedGreen,cappedCore,siteRadius_neg]
  linarith

theorem cappedGreen_le (ρ : ℝ) (hz : 0 < siteRadius ℓ z) :
    cappedGreen ℓ ρ z ≤ greenKernel ℓ 1 z := by
  unfold cappedGreen greenKernel centeredCore
  gcongr
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_left unitCore.nonneg hz
      (le_max_right ρ _)) (by positivity)

theorem cappedGreen_floor (hs : 1 < ℓ/2) (ρ : ℝ) (z : Site) :
    cappedCore ℓ ρ z - (1 + regularGreenCost 1) ≤ cappedGreen ℓ ρ z := by
  have hl : 1 ≤ ℓ := by linarith
  have hp := zero_lt_one.trans_le hl
  have hb : 1 / ℓ^3 ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ hl)
  unfold cappedGreen
  linarith only [hb,coreMean hp hs,(neg_le_abs _).trans (longKernel_bound hp zero_lt_one z)]

theorem cappedGreen_bound (hs : 1 < ℓ/2) (ρ : ℝ) (z : Site) :
    |cappedGreen ℓ ρ z| ≤ cappedCore ℓ ρ z + (1 + regularGreenCost 1) := by
  have hp : 0 < ℓ := by linarith
  apply abs_le.mpr
  constructor
  · linarith only [cappedGreen_floor hs ρ z,cappedCore_nn hp ρ z]
  · unfold cappedGreen
    linarith only [show 0 ≤ ∫ t, siteCore ℓ 1 t from integral_nonneg (siteCore_nn hp 1),
      (le_abs_self _).trans (longKernel_bound hp zero_lt_one z)]

end CoulombBEC
