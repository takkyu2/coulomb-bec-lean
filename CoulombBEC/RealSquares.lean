module

public import CoulombBEC.RealAverages

/-!
# Absorption estimates in the mean square norm
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

variable [Fintype A] {f g : A → ℝ}

theorem bracket_cs (f g : A → ℝ) : |bracket f g| ≤ rms f * rms g := rms_cs ..

theorem bracket_young (f g : A → ℝ) (a : ℝ) :
    2*a*|bracket f g| ≤ a^2*square f + square g := by
  rw [← rms_square,← rms_square]
  rcases le_total 0 a with ha|ha
  · linarith only [sq_nonneg (a*rms f-rms g),mul_le_mul_of_nonneg_left (bracket_cs f g) ha]
  exact le_trans (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos zero_le_two ha)
    (abs_nonneg _)) (by positivity)

theorem square_pair (f g : A → ℝ) : square (f+g) ≤ 2*(square f+square g) := by
  rw [square_add]
  linarith only [square_diff f g,square_nn (f-g)]

theorem square_sep (f g : A → ℝ) : square (f-g) ≤ 2*(square f+square g) := by
  rw [square_diff]
  linarith only [square_add f g,square_nn (f+g)]

theorem square_symm (f g : A → ℝ) : square (f-g) = square (g-f) := by
  rw [square_diff,square_diff,bracket_swap]
  ring

theorem square_upper {M : ℝ} (hf : rms f ≤ M) : square f ≤ M^2 :=
  (rms_square f).symm.le.trans (pow_le_pow_left₀ (rms_nn f) hf _)

theorem square_rms {M : ℝ} (h : rms f ≤ M * rms g) :
    square f ≤ M^2 * square g := by
  rw [← rms_square g,← mul_pow]
  exact square_upper h

theorem square_dominance (hf : ∀ x, 0 ≤ f x) (he : ∀ x, f x ≤ g x) :
    square f ≤ square g := square_le fun x ↦ pow_le_pow_left₀ (hf x) (he x) _

theorem square_abs_dom (h : ∀ x, |f x| ≤ g x) :
    square f ≤ square g := square_le fun x ↦ by
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h x) 2

end Turn

end CoulombBEC
