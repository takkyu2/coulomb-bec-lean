module

public import CoulombBEC.LocalDiagonal

/-!
# Uniform change of the fitted multiplier under an arbitrary one-label replacement
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

variable [Fintype A] {u : A → ℝ} {R : Family N A → Prop} {M : ℝ} {f : Family N A → ℝ}

variable {a : Kernel N A} {δ c U : ℝ}

theorem Adapted.change_bound (ha : Adapted u a δ c) (h : Cut R u u M)
    (hu : (𝔼 x, u x) = 1) (hb : ∀ x, u x ≤ U)
    (Y : Family N A) (q : Move N A) (hy : R Y) :
    |drop (mult u a) Y q| ≤ M*c + 2*(U/N)*δ := by
  rw [drop,mult,mult,← expect_sub_distrib]
  apply (abs_avg _).trans
  apply (expect_le_expect fun p _ ↦ ha.step h.start Y p q).trans
  simp only [expect_add_distrib]
  rw [← expect_mul,← expect_mul,← expect_mul,tally_diagonal hu,tally_diagonal hu]
  change total (toll u u) Y * _ + _ ≤ _
  rw [total_toll,hu,mul_one,two_mul,add_mul]
  have ht (x : A) := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (hb x) (by positivity : 0 ≤ (N:ℝ))) ha.nn
  exact add_le_add (mul_le_mul_of_nonneg_right (h.cap₁ Y hy) ha.variation)
    (add_le_add (ht _) (ht _))

end Turn

end CoulombBEC
