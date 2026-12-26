module

public import CoulombBEC.SamplingKernel
public import CoulombBEC.Position

/-!
# Normalization and averaged differences of the sampling kernel
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Real

namespace CoulombBEC

open scoped ComplexConjugate

variable {L : ℝ}

theorem sampler_coeff (hL : 0 < L) (p : Wave) :
    (∫ z : Site, (sampler L z : ℂ) * waveFn (-p) z) = (cloudW L p : ℂ) := by
  let f (q : Wave) (z : Site) := (cloudW L q : ℂ) * waveFn (q-p) z
  have he (z : Site) : (sampler L z : ℂ) * waveFn (-p) z = ∑' q, f q z := by
    rw [← (sampler_char hL z).tsum_eq,← tsum_mul_right]
    exact tsum_congr fun q ↦ by simp only [f,sub_eq_add_neg,wave_add,mul_assoc]
  have hi (q) : Integrable (f q) volume :=
    (continuous_const.mul (waveFn (q-p)).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hs : Summable (fun q ↦ ∫ z, ‖f q z‖) := by
    simp only [f,norm_mul,wave_norm,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (cloudW_pos hL _),mul_one,integral_const,probReal_univ,one_smul]
    exact (cloudW_sum hL).summable
  simp_rw [he]
  rw [← integral_tsum_of_summable_integral_norm hi hs]
  simp [f, integral_const_mul,wave_integral,sub_eq_zero]

theorem sampler_integrable (hL : 0 < L) : Integrable (sampler L) volume :=
  (sampler_continuous hL).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem sampler_mass (hL : 0 < L) : (∫ z : Site, sampler L z) = 1 := by
  have hs : (∫ z : Site, (sampler L z : ℂ)) = 1 := by
    simpa [cloudW_zero hL] using sampler_coeff hL 0
  have hi : Integrable (fun z ↦ (sampler L z : ℂ)) := (sampler_integrable hL).ofReal
  simpa [hs] using integral_re hi

theorem sampler_integral (hL : 0 < L) (p : Wave) :
    (∫ z : Site, sampler L z * (waveFn (-p) z).re) = cloudW L p := by
  have hi : Integrable (fun z ↦ (sampler L z : ℂ) * waveFn (-p) z) :=
    ((Complex.continuous_ofReal.comp (sampler_continuous hL)).mul (waveFn (-p)).continuous
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he := integral_re hi
  rw [sampler_coeff hL p] at he
  simpa using he

theorem sampler_difference (hL : 0 < L) (p : Wave) :
    (∫ z : Site, sampler L z * ‖waveFn p z - 1‖ ^ 2) = 2*(1 - cloudW L p) := by
  have hc : Continuous (fun z : Site ↦ sampler L z * (waveFn (-p) z).re) :=
    (sampler_continuous hL).mul (Complex.continuous_re.comp (waveFn _).continuous)
  have he (z : Site) : sampler L z * ‖waveFn p z - 1‖ ^ 2 =
      2 * (sampler L z - sampler L z * (waveFn (-p) z).re) := by
    have hh := complex_sq_re_im (waveFn p z)
    rw [wave_norm] at hh
    rw [complex_sq_re_im,wave_neg]
    simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,Complex.conj_re]
    linear_combination -sampler L z * hh
  simp_rw [he]
  rw [integral_const_mul,integral_sub (sampler_integrable hL)
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    sampler_mass hL,sampler_integral hL]

end CoulombBEC
