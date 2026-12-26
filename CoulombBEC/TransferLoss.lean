module

public import CoulombBEC.TransferNorm

/-!
# Integrated inequality and the antisymmetric transfer
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

variable [Fintype A]

def positiveLoss (f a b : A → ℝ) := 𝔼 y, max (a y ^ 2 - f y * b y) 0

theorem loss_nn (f a b : A → ℝ) : 0 ≤ positiveLoss f a b :=
  Finset.expect_nonneg fun _ _ ↦ le_max_right ..

theorem loss_le (f a b : A → ℝ) : square a - bracket f b ≤ positiveLoss f a b := by
  rw [square_eq,bracket,← expect_sub_distrib]
  exact expect_le_expect fun _ _ ↦ le_max_left ..

theorem loss_scale (f a b : A → ℝ) (p : ℝ) :
    positiveLoss f (p • a) (p^2 • b) = p^2*positiveLoss f a b := by
  rw [positiveLoss,positiveLoss,mul_expect]
  refine expect_congr rfl fun y _ ↦ ?_
  rw [mul_max_of_nonneg _ _ (sq_nonneg p),mul_zero]
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,mul_sub,mul_left_comm (f y)]

def once (u v : A → ℝ) (f r : Family N A → ℝ) := shift u v f + r

def twice (u v : A → ℝ) (f r s : Family N A → ℝ) :=
  shift u v (shift u v f) + (2:ℝ) • shift u v r + s

theorem loss_delta (u v : A → ℝ) (f r s : Family N A → ℝ) :
    square (shift u v f) - bracket f (shift u v (shift u v f)) ≤
      positiveLoss f (once u v f r) (twice u v f r s) -
      2 * bracket (shift u v f-shift v u f) r + bracket f s := by
  have hs := loss_le f (once u v f r) (twice u v f r s)
  rw [once,square_add,twice,bracket_add,bracket_add,bracket_scale,shift_adjoint u v f r] at hs
  rw [once,twice,sub_bracket]
  linarith only [hs,square_nn r]

theorem absorb_linear (J r : A → ℝ) : -4*bracket J r ≤ square J/2 + 8*square r := by
  have h := square_nn (J + (4:ℝ) • r)
  rw [square_add,bracket_scale,square_scale] at h
  linarith only [h]

end Turn

end CoulombBEC
