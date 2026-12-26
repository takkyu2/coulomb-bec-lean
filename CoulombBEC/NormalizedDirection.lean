module

public import CoulombBEC.SampledBalls

/-!
# Derivative control of each coordinate after normalizing a vector of smooth functions
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {J : Type} [Fintype J] {N : ℕ} {ℓ : ℝ} {Z : J → Torus N → ℝ}

def rayLength (Z : J → Torus N → ℝ) (X : Torus N) := Real.sqrt (∑ y, Z y X ^ 2)
def rayCoord (Z : J → Torus N → ℝ) (y : J) (X : Torus N) :=
  Z y X * (rayLength Z X)⁻¹

theorem rayLength_sq (Z : J → Torus N → ℝ) (X : Torus N) :
    rayLength Z X ^ 2 = ∑ y, Z y X^2 :=
  Real.sq_sqrt (sum_nonneg (fun _ _ ↦ sq_nonneg _))

theorem rayCoord_sq (Z : J → Torus N → ℝ) (y : J) (X : Torus N) :
    rayCoord Z y X ^ 2 = Z y X^2 / ∑ z, Z z X^2 := by
  rw [rayCoord,mul_pow,inv_pow,rayLength_sq,div_eq_mul_inv]

variable (hz : ∀ y, BoxSmooth ℓ (Z y)) (hp : ∀ X, 1/2 ≤ ∑ y, Z y X^2)
include hp

theorem rayLength_pos (X : Torus N) : 0 < rayLength Z X :=
  Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) (hp X))

include hz

theorem rayLength_smooth : BoxSmooth ℓ (rayLength Z) :=
  (BoxSmooth.finSum (s:=univ) (fun y _ ↦ (hz y).sq)).sqrt
    (fun X ↦ lt_of_lt_of_le (by norm_num) (hp X))

theorem rayCoord_smooth (y : J) : BoxSmooth ℓ (rayCoord Z y) :=
  (hz y).mul ((rayLength_smooth hz hp).inv (fun X ↦ (rayLength_pos hp X).ne'))

theorem rayLength_diff (hl : 0 < ℓ) (a : Axis N) (X : Torus N) :
    axisD ℓ a (rayLength Z) X ^ 2 ≤ ∑ y, axisD ℓ a (Z y) X ^ 2 := by
  have h0 := rayLength_pos hp X
  have ht : Varies ℓ a X (rayLength Z)
      ((∑ y, Z y X * axisD ℓ a (Z y) X) / rayLength Z X) := by
    have he := (Varies.total fun y ↦ ((hz y).varies hl a X).squares).root
      (lt_of_lt_of_le (by norm_num) (hp X))
    simp only [mul_assoc,← mul_sum] at he
    rw [← mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact he
  rw [ht.value,div_pow,div_le_iff₀ (sq_pos_of_pos h0),rayLength_sq,mul_comm (∑ _, _)]
  exact sum_mul_sq_le_sq_mul_sq univ (fun y ↦ Z y X) (fun y ↦ axisD ℓ a (Z y) X)

theorem rayCoord_cost (hl : 0 < ℓ) (y : J) (X : Torus N) :
    realDir ℓ (rayCoord Z y) X ≤
      4 * (realDir ℓ (Z y) X + rayCoord Z y X^2 * ∑ z, realDir ℓ (Z z) X) := by
  have he : rayCoord Z y * rayLength Z = Z y := by
    funext Y
    simp only [Pi.mul_apply,rayCoord,mul_assoc,inv_mul_cancel₀ (rayLength_pos hp Y).ne',mul_one]
  unfold realDir
  conv_rhs => rhs; rhs; rhs; rw [sum_comm]
  rw [mul_sum,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun a _ ↦ ?_
  have hd := congrFun ((rayCoord_smooth hz hp y).d_mul (rayLength_smooth hz hp) hl a) X
  rw [he,Pi.add_apply,Pi.mul_apply,Pi.mul_apply] at hd
  have hh : 1/2 ≤ rayLength Z X ^2 := (rayLength_sq Z X).symm ▸ hp X
  have hb := mul_le_mul_of_nonneg_left (rayLength_diff hz hp hl a X) (sq_nonneg (rayCoord Z y X))
  rw [hd]
  nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (axisD ℓ a (rayCoord Z y) X)),hb,
    sq_nonneg (axisD ℓ a (rayCoord Z y) X * rayLength Z X +
      2*rayCoord Z y X * axisD ℓ a (rayLength Z) X)]

end CoulombBEC
