module

public import CoulombBEC.MeanNorms

/-!
# Bilinear identities and variance on a finite probability space
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

variable [Fintype A]

def bracket (f g : A → ℝ) := 𝔼 x, f x * g x
def square (f : A → ℝ) := bracket f f

theorem bracket_swap (f g : A → ℝ) : bracket f g = bracket g f :=
  expect_congr rfl fun _ _ ↦ mul_comm ..

theorem bracket_add (f g h : A → ℝ) : bracket f (g+h) = bracket f g + bracket f h := by
  simp only [bracket,Pi.add_apply,mul_add,expect_add_distrib]

theorem bracket_sub (f g h : A → ℝ) : bracket f (g-h) = bracket f g - bracket f h := by
  simp only [bracket,Pi.sub_apply,mul_sub,expect_sub_distrib]

theorem add_bracket (f g h : A → ℝ) : bracket (f+g) h = bracket f h + bracket g h := by
  simp only [bracket,Pi.add_apply,add_mul,expect_add_distrib]

theorem sub_bracket (f g h : A → ℝ) : bracket (f-g) h = bracket f h - bracket g h := by
  simp only [bracket,Pi.sub_apply,sub_mul,expect_sub_distrib]

theorem bracket_scale (f g : A → ℝ) (c : ℝ) : bracket f (c • g) = c*bracket f g := by
  simp only [bracket,Pi.smul_apply,smul_eq_mul,mul_left_comm _ c,← mul_expect]

theorem scale_bracket (f g : A → ℝ) (c : ℝ) : bracket (c • f) g = c*bracket f g := by
  rw [bracket_swap,bracket_scale,bracket_swap]

theorem square_eq (f : A → ℝ) : square f = 𝔼 x, f x ^ 2 := by simp only [square,bracket,sq]

theorem rms_square (f : A → ℝ) : rms f ^ 2 = square f := (rms_sq _).trans (square_eq f).symm

theorem square_nn (f : A → ℝ) : 0 ≤ square f := (rms_square f) ▸ sq_nonneg _

theorem square_le {f g : A → ℝ} (h : ∀ x, (f x)^2 ≤ (g x)^2) : square f ≤ square g := by
  rw [square_eq,square_eq]
  exact expect_le_expect fun x _ ↦ h x

theorem square_diff (f g : A → ℝ) :
    square (f-g) = square f - 2*bracket f g + square g := by
  rw [square,sub_bracket,bracket_sub,bracket_sub,bracket_swap g f]
  unfold square
  ring

theorem square_add (f g : A → ℝ) :
    square (f+g) = square f + 2*bracket f g + square g := by
  rw [square,add_bracket,bracket_add,bracket_add,bracket_swap g f]
  unfold square
  ring

theorem square_scale (f : A → ℝ) (a : ℝ) : square (a • f) = a^2*square f := by
  rw [square,scale_bracket,bracket_scale,sq,← mul_assoc,square]

end Turn

end CoulombBEC
