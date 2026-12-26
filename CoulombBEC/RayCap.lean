module

public import CoulombBEC.ProbeFloor
public import CoulombBEC.LabelSquares

/-!
# Gradient bound for a normalized vector at its actual scale
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {J : Type} [Fintype J] {N : ℕ} {ℓ : ℝ} {Z : J → Torus N → ℝ}

theorem rayCoord_unit (hp : ∀ X, 1/2 ≤ ∑ y, Z y X^2) (X : Torus N) :
    ∑ j, rayCoord Z j X^2 = 1 := by
  simp only [rayCoord_sq,← sum_div]
  exact div_self (lt_of_lt_of_le (by norm_num) (hp X)).ne'

theorem rayCoord_grad (hz : ∀ y, BoxSmooth ℓ (Z y)) (hp : ∀ X, 1/2 ≤ ∑ y, Z y X^2)
    (hl : 0 < ℓ) (a : Axis N) (X : Torus N) :
    (∑ y, axisD ℓ a (rayCoord Z y) X ^ 2) * (∑ y, Z y X^2) ≤
      4 * ∑ z, axisD ℓ a (Z z) X^2 := by
  have ht (y : J) : axisD ℓ a (rayCoord Z y) X ^ 2 * (∑ y, Z y X^2) ≤
      2 * ((axisD ℓ a (Z y) X)^2 + rayCoord Z y X^2 * axisD ℓ a (rayLength Z) X^2) := by
    have he : rayCoord Z y * rayLength Z = Z y := by
      funext Y
      simp only [Pi.mul_apply,rayCoord,mul_assoc,inv_mul_cancel₀ (rayLength_pos hp Y).ne',mul_one]
    have hd := congrFun ((rayCoord_smooth hz hp y).d_mul (rayLength_smooth hz hp) hl a) X
    rw [he,Pi.add_apply,Pi.mul_apply,Pi.mul_apply] at hd
    rw [hd,← rayLength_sq]
    nlinarith only [sq_nonneg (axisD ℓ a (rayCoord Z y) X * rayLength Z X +
      2*rayCoord Z y X * axisD ℓ a (rayLength Z) X)]
  rw [sum_mul]
  refine (sum_le_sum fun y _ ↦ ht y).trans ?_
  rw [← mul_sum,sum_add_distrib,← sum_mul,rayCoord_unit hp,one_mul]
  linarith only [rayLength_diff hz hp hl a X]

theorem rayCoord_scaled (hz : ∀ y, BoxSmooth ℓ (Z y)) (hp : ∀ X, 1/2 ≤ ∑ y, Z y X^2)
    (hl : 0 < ℓ) (X : Torus N) :
    (∑ y, realDir ℓ (rayCoord Z y) X) * (∑ y, Z y X^2) ≤
      4 * ∑ z, realDir ℓ (Z z) X := by
  unfold realDir
  conv_lhs => lhs; rw [sum_comm]
  conv_rhs => rhs; rw [sum_comm]
  rw [sum_mul,mul_sum]
  exact sum_le_sum fun a _ ↦ rayCoord_grad hz hp hl a X

theorem realDir_scale_sq {V : Torus N → ℝ} (hv : BoxSmooth ℓ V) (hl : 0 < ℓ)
    (X : Torus N) (c : ℝ) :
    realDir ℓ (fun Y ↦ c * V Y) X = c^2 * realDir ℓ V X := by
  unfold realDir
  rw [mul_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [((Varies.fixed c).times (hv.varies hl a X)).value,zero_mul,zero_add,mul_pow]

end CoulombBEC
