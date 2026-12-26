module

public import CoulombBEC.ChargeRedistribution

/-!
# A positive, box-independent neutralizing constant and a fixed inner gain
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real
open scoped ContDiff
variable {ℓ R r : ℝ}

def neutralMass (R : ℝ) := radTransform (smearAt R) 0 / (4*π)

theorem loss_integral (hl : 0 < ℓ) (hr : 0 < R) (hs : R < ℓ/2) :
    (∫ z, lossKernel ℓ R z) = neutralMass R / ℓ^3 := by
  have he := loss_coeff hl hr hs 0
  simpa only [siteCoeff,neg_zero,wave_zero,one_mul,integral_complex_ofReal,point_zero,
    neutralMass,Complex.ofReal_inj] using he

theorem loss_inner (hr : 0 < R) : ∃ d : ℝ, 0 < d ∧ d < R ∧
    ∀ r : ℝ, 0 < r → r ≤ d → 1 ≤ lossRad R r := by
  have hh : smearAt R 0 = 1 := by
    simp only [smearAt,stretchProfile,mul_zero,smear_flat.eq_of_nhds]
    norm_num
  have hc : Continuous (smearAt R) := (smear_regular.dilate hr).smooth.continuous
  have he : ∀ᶠ x in 𝓝 (0:ℝ), 4*π*x < smearAt R x :=
    (show Continuous (fun x : ℝ ↦ 4*π*x) by fun_prop).continuousAt.eventually_lt
      hc.continuousAt (by rw [hh]; simp)
  obtain ⟨d,hd,hx⟩ := Metric.nhds_basis_closedBall.mem_iff.mp he
  refine ⟨min d (R/2),lt_min hd (by positivity),min_lt_of_right_lt (by linarith),?_⟩
  intro r hp he
  have ht : 4*π*r < smearAt R r := hx (show r ∈ Metric.closedBall (0:ℝ) d by
    rw [Metric.mem_closedBall,dist_zero_right,norm_of_nonneg hp.le]; exact (le_min_iff.mp he).1)
  rw [lossRad,radQuot,le_div_iff₀ (by positivity),le_div_iff₀ hp]
  linarith only [ht]

theorem neutralMass_pos (hr : 0 < R) : 0 < neutralMass R := by
  obtain ⟨d,hd,hdR,he⟩ := loss_inner hr
  let ℓ := 4*R
  have hl : 0 < ℓ := by unfold ℓ; positivity
  have hs : R < ℓ/2 := by unfold ℓ; linarith
  have hi := (loss_lp hl hr hs).integrable (by norm_num)
  have hx (z : Site) : ballKernel ℓ d 2 z ≤ lossKernel ℓ R z := by
    by_cases h : siteRadius ℓ z ∈ Set.Ioc 0 d
    · rw [ballKernel,ballPower,Set.indicator_of_mem h,div_self (pow_ne_zero _ h.1.ne')]
      exact he _ h.1 h.2
    · rw [ballKernel,ballPower,Set.indicator_of_notMem h]
      exact loss_nn hr (radius_nn hl z)
  have ht := integral_mono (ballKernel_int hl hd (hdR.trans hs) 2) hi hx
  rw [ballKernel_integral hl hd (hdR.trans hs),loss_integral hl hr hs] at ht
  have he' := (ballMass_pos hl hd 2).trans_le ht
  rwa [lt_div_iff₀ (by positivity),zero_mul] at he'

end CoulombBEC
