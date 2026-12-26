module

public import CoulombBEC.Sites
public import CoulombBEC.CloudSlope

/-!
# A continuous nonnegative kernel with exact Fourier mass one
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Real

namespace CoulombBEC

open scoped ComplexConjugate

variable {L : ℝ}

def seriesW (L : ℝ) (z : Site) := ∑' q, (profileW L q : ℂ) * waveFn q z
def sampler (L : ℝ) (z : Site) := ‖seriesW L z‖ ^ 2 / gramZ L

theorem sampler_nn (hL : 0 < L) (z : Site) : 0 ≤ sampler L z :=
  div_nonneg (sq_nonneg _) (gram_pos hL).le

theorem profileW_char (L : ℝ) (p : Wave) (z : Site) :
    ‖(profileW L p : ℂ) * waveFn p z‖ = profileW L p := by
  rw [norm_mul,wave_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (profileW_pos _ _),mul_one]

theorem seriesW_norm (hL : 0 < L) (z : Site) :
    Summable (fun q ↦ ‖(profileW L q : ℂ) * waveFn q z‖) := by
  simp only [profileW_char]
  exact profileW_sum hL

theorem sampler_continuous (hL : 0 < L) : Continuous (sampler L) := by
  have hc : Continuous (seriesW L) := continuous_tsum
    (fun q ↦ continuous_const.mul (waveFn q).continuous)
    (profileW_sum hL) (fun q z ↦ (profileW_char L q z).le)
  exact (hc.norm.pow 2).div_const _

theorem sampler_zero (hL : 1 ≤ L) : sampler L 0 ≤ samplingCost * L ^ 3 := by
  have hl := zero_lt_one.trans_le hL
  rw [sampler,div_le_iff₀ (gram_pos hl)]
  simpa [seriesW,← Complex.ofReal_tsum] using profileW_bound hL

theorem sampler_char (hL : 0 < L) (z : Site) :
    HasSum (fun p ↦ (cloudW L p : ℂ) * waveFn p z) (sampler L z : ℂ) := by
  let u (p : Wave) := (profileW L p : ℂ) * waveFn p z
  have hu : HasSum u (seriesW L z) := (seriesW_norm hL z).of_norm.hasSum
  have hv : HasSum (fun p ↦ conj (u p)) (conj (seriesW L z)) := hu.star
  have hs := diffs.hasSum_iff.mpr (hv.mul hu
    (summable_mul_of_summable_norm hv.summable.norm hu.summable.norm))
  have hh (p : Wave) : HasSum (fun q ↦ conj (u q) * u (q+p))
      ((overlapW L p : ℂ) * waveFn p z) := by
    refine ((Complex.hasSum_ofReal.mpr (overlapW_sum hL p)).mul_right _).congr_fun fun q ↦ ?_
    simp only [u,wave_add,map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
    have he : conj (waveFn q z) * waveFn q z = 1 := by rw [Complex.conj_mul',wave_norm]; norm_num
    linear_combination (profileW L q : ℂ) * profileW L (q+p) * waveFn p z * he
  have h := hs.prod_fiberwise (g := fun p ↦ (overlapW L p : ℂ) * waveFn p z) hh
  rw [Complex.conj_mul'] at h
  convert h.div_const (gramZ L : ℂ) using 1
  · ext p
    rw [cloudW,Complex.ofReal_div]
    ring
  · rw [sampler,Complex.ofReal_div,Complex.ofReal_pow]

theorem sampler_symm (hL : 0 < L) (z : Site) :
    sampler L (-z) = sampler L z := by
  apply Complex.ofReal_injective
  refine (sampler_char hL (-z)).unique ?_
  simpa only [wave_inv,map_mul,Complex.conj_ofReal] using
    (show HasSum (fun p ↦ conj ((cloudW L p : ℂ) * waveFn p z)) (conj (sampler L z : ℂ))
      from (sampler_char hL z).star)

end CoulombBEC
