module

public import CoulombBEC.SamplingBound
public import CoulombBEC.SamplingMass

/-!
# Averaged variation at a point cloud controlled by the first two derivatives
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset

namespace CoulombBEC

open scoped ComplexConjugate

variable {ι : Type*} {L : ℝ}

theorem spectral_variation (hL : 0 < L) (p : Wave) :
    2 * (1-cloudW L p) / cloudW L p ≤ 32 * energy L p + 8 * energy L p ^ 2 := by
  let t := energy L p
  have ht : 0 ≤ t := energy_nonneg _ _
  have hp := cloudW_pos hL p
  have hb := cloudW_lower hL p
  refine (div_le_iff₀ hp).mpr (le_trans ?_
    (mul_le_mul_of_nonneg_left hb (show 0 ≤ 32 * t + 8 * t ^ 2 by positivity)))
  unfold profileW weight
  change 2 * (1-cloudW L p) ≤ (32*t + 8*t^2) * ((1 / (1+t)) ^ 2 / 4)
  have hx : 1-cloudW L p ≤ 2*t := cloudW_slope hL p
  have hh := mul_nonneg hp.le (show 0 ≤ 2*t+t^2 by positivity)
  field_simp
  nlinarith

def waveBudget (L : ℝ) (t : Finset Wave) (u : Wave → ℂ) :=
  ∑ p ∈ t, (32 * energy L p + 8 * energy L p ^ 2) * ‖u p‖^2

theorem wave_continuous (t : Finset Wave) (u : Wave → ℂ) : Continuous (wavePoly t u) :=
  continuous_finsetSum _ (fun p _ ↦ continuous_const.mul (waveFn p).continuous)

theorem integral_sample_diff (hL : 0 < L) (t : Finset Wave) (u : Wave → ℂ)
    (s : Finset ι) (z : ι → Site) :
    (∫ r : Site, sampler L r * ∑ j ∈ s, ‖wavePoly t u (z j + r) - wavePoly t u (z j)‖^2 /
      sampleRow L s z j) ≤ waveBudget L t u := by
  let v (p : Wave) (r : Site) :=
    (‖u p‖ ^ 2 / cloudW L p) * (sampler L r * ‖waveFn p r - 1‖^2)
  have hi (p) : Integrable (v p) := by
    have hc : Continuous (v p) :=
      continuous_const.mul ((sampler_continuous hL).mul
        (((waveFn p).continuous.sub continuous_const).norm.pow 2))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj (j) : Continuous (fun r ↦ ‖wavePoly t u (z j + r) - wavePoly t u (z j)‖^2 /
      sampleRow L s z j) :=
    ((((wave_continuous t u).comp (continuous_const.add continuous_id)).sub
      continuous_const).norm.pow 2).div_const _
  have hc := (sampler_continuous hL).mul (continuous_finsetSum s fun j _ ↦ hj j)
  calc
    _ ≤ ∫ r, ∑ p ∈ t, v p r := by
      refine integral_mono (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (integrable_finsetSum _ fun p _ ↦ hi p) fun r ↦ ?_
      let f (p : Wave) := u p * (waveFn p r - 1)
      have he (x : Site) : wavePoly t u (x+r) - wavePoly t u x = wavePoly t f x := by
        rw [wavePoly,wavePoly,← sum_sub_distrib]
        exact sum_congr rfl fun p _ ↦ by rw [wave_translate]; unfold f; ring
      simp only [he]
      refine (mul_le_mul_of_nonneg_left (sampling_bound hL s z t f) (sampler_nn hL r)).trans_eq ?_
      rw [mul_sum]
      exact sum_congr rfl fun p _ ↦ by simp only [v,f,norm_mul,mul_pow];ring
    _ ≤ _ := by
      rw [integral_finsetSum _ fun p _ ↦ hi p]
      refine sum_le_sum fun p _ ↦ ?_
      simp only [v,integral_const_mul,sampler_difference hL]
      exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right
        (spectral_variation hL p) (sq_nonneg _))

end CoulombBEC
