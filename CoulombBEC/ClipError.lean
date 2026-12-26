module

public import CoulombBEC.VelocityClip

/-!
# Pointwise quadratic truncation error from the existing fourth-moment tail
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

variable {δ m : ℝ}

theorem clip_rescale (hm : 0 < m) {x z : ℂ} (hz : ‖z‖ = ‖x‖ / m) :
    exceptional 1 z = exceptional m x / m^2 := by
  rw [exceptional,exceptional,hz]
  field_simp

theorem clip_error (h : 0 < δ) (hu : δ ≤ 1) (z : ℂ) :
    ‖z-clip δ z‖^2 ≤ exceptional 1 z / δ^2 := by
  have he : ((δ+‖z‖:ℝ):ℂ)*(z-clip δ z) = (‖z‖:ℂ)*z := by
    rw [mul_sub,clip_mul h,Complex.ofReal_add]
    ring
  have hx := congrArg (fun a : ℂ ↦ ‖a‖^2) he
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),abs_of_pos (show 0 < δ + ‖z‖ by positivity),mul_pow] at hx
  have hd : (1^2 + ‖z‖^2) * δ^2 ≤ (δ + ‖z‖)^2 := by
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.le hu 2) (sq_nonneg ‖z‖),
      mul_nonneg h.le (norm_nonneg z)]
  rw [exceptional,div_mul_eq_mul_div,div_div]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm,← hx]
  exact mul_le_mul_of_nonneg_right hd (sq_nonneg _)

end Walk

end CoulombBEC
