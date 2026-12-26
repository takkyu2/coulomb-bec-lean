module

public import CoulombBEC.FieldTails

/-!
# A continuous bounded approximation of the logarithmic velocity
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real
open scoped BigOperators

namespace Walk

variable {b : Box} {F : FieldFn b.N} {ψ : Amp b.N}

def clip (δ : ℝ) (z : ℂ) := ((δ/(δ+‖z‖):ℝ):ℂ)*z

variable {δ : ℝ}

theorem clip_cont (h : 0 < δ) : Continuous (clip δ) := by
  exact (Complex.continuous_ofReal.comp
    (continuous_const.div (continuous_const.add continuous_norm)
      (fun z : ℂ ↦ (show 0 < δ+‖z‖ by positivity).ne'))).mul continuous_id

theorem clip_size (h : 0 < δ) (z : ℂ) : ‖clip δ z‖ ≤ δ := by
  rw [clip,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < δ/(δ+‖z‖)),div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [sq_nonneg δ]

theorem clip_mul (h : 0 < δ) (z : ℂ) : ((δ+‖z‖:ℝ):ℂ)*clip δ z = δ*z := by
  rw [clip,← mul_assoc,← Complex.ofReal_mul,mul_div_cancel₀ _ (by positivity)]

theorem clip_dist (h : 0 < δ) (x y : ℂ) : ‖clip δ x-clip δ y‖ ≤ 2*‖x-y‖ := by
  have he : ((δ+‖x‖:ℝ):ℂ)*(clip δ x - clip δ y) =
      δ*(x-y) + ((‖y‖-‖x‖:ℝ):ℂ)*clip δ y := by
    rw [mul_sub,clip_mul h,show ‖y‖-‖x‖ = δ+‖y‖-(δ+‖x‖) by ring,
      Complex.ofReal_sub,sub_mul,clip_mul h]
    ring
  apply (mul_le_mul_iff_right₀ (show 0 < δ+‖x‖ by positivity)).mp
  have he' := congrArg norm he
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < δ+‖x‖)] at he'
  rw [he']
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h,norm_mul,Complex.norm_real,
    Real.norm_eq_abs]
  have hh := abs_norm_sub_norm_le y x
  rw [norm_sub_rev] at hh
  linarith only [mul_le_mul hh (clip_size h y) (norm_nonneg _) (norm_nonneg _),
    mul_nonneg (norm_nonneg x) (norm_nonneg (x-y))]

end Walk

end CoulombBEC
