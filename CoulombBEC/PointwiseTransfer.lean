module

public import CoulombBEC.TransferLoss

/-!
# Positive and negative differences from a pointwise transfer inequality
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

def plus (g f : A → ℝ) (y : A) := max (g y - f y) 0

theorem pos_bound {f : ℝ} (hf : 0 ≤ f) (g r b : ℝ) :
    max (g-f) 0 ^ 2 ≤ 4*(max ((g+r)^2 - f*b) 0 + r^2 + (b-f)^2) := by
  have he : 0 ≤ max ((g+r)^2-f*b) 0 := le_max_right ..
  rcases le_total 0 (g-f) with h|h
  · rw [max_eq_left h]
    rcases le_total (g-f) (-2*r) with hr|hr
    · linarith only [pow_le_pow_left₀ h hr 2,he,sq_nonneg (b-f)]
    rcases le_total (g-f) (b-f) with hb|hb
    · linarith only [pow_le_pow_left₀ h hb 2,he,sq_nonneg r,sq_nonneg (b-f)]
    have hh : f+(g-f)/2 ≤ g+r := by linarith only [hr]
    linarith only [pow_le_pow_left₀ (add_nonneg hf (div_nonneg h zero_le_two)) hh 2,
      mul_le_mul_of_nonneg_left hb hf,le_max_left ((g+r)^2 - f*b) 0,sq_nonneg r,sq_nonneg (b-f)]
  rw [max_eq_right h]
  exact (zero_pow (by decide : 2 ≠ 0)).le.trans (by positivity)

variable [Fintype A]

theorem square_plus {f : A → ℝ} (hf : ∀ y, 0 ≤ f y) (g r b : A → ℝ) :
    square (plus g f) ≤
      4*(positiveLoss f (g+r) b + square r + square (b-f)) := by
  simp only [square_eq,positiveLoss,Pi.add_apply,Pi.sub_apply,← expect_add_distrib,mul_expect]
  exact expect_le_expect fun y _ ↦ pos_bound (hf y) ..

theorem square_sides (f g : A → ℝ) : square (g-f) = square (plus g f) + square (plus f g) := by
  rw [square_eq,square_eq,square_eq,← expect_add_distrib]
  refine expect_congr rfl fun y _ ↦ ?_
  simp only [plus,Pi.sub_apply]
  rcases le_total (f y) (g y) with h|h
  · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
    ring
  rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
  ring

end Turn

end CoulombBEC
