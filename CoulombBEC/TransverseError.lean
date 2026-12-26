module

public import CoulombBEC.LocalMultiplier

/-!
# Error of the fitted return multiplier on the restricted wave
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

variable [Fintype A] {u : A → ℝ} {R : Family N A → Prop} {M : ℝ} {f : Family N A → ℝ}

theorem Cut.fit (h : Cut R u u M) (hf : Lives R f) (a : Kernel N A) :
    square (dissipate u f - mult u a * f) ≤ M * errorMean u f a := by
  rw [square_eq,errorMean,edge,mul_expect]
  refine expect_le_expect fun Y _ ↦ ?_
  rw [Pi.sub_apply,Pi.mul_apply,mult,dissipate,expect_mul,← expect_sub_distrib]
  have he (p : Move N A) : toll u u Y p * drop f Y p - toll u u Y p * a Y p * f Y =
      toll u u Y p * residual f a Y p := by rw [residual,mul_sub,mul_assoc]
  simp_rw [he]
  apply h.cauchy
  intro hy
  rw [expect_eq_sum_div_card,sum_eq_zero,zero_div]
  intro p _
  by_cases hp : toll u u Y p = 0
  · rw [hp,zero_mul]
  simp [residual,drop,hf Y hy,hf _ (mt (h.stable Y p hp).mp hy)]

theorem Cut.restrict_error (h : Cut R u u M) (f : Family N A → ℝ) (a : Kernel N A) :
    errorMean u (restrict R f) a ≤ errorMean u f a := by
  refine expect_le_expect fun Y _ ↦ expect_le_expect fun p _ ↦ ?_
  by_cases ht : toll u u Y p = 0
  · simp only [ht,zero_mul,le_refl]
  apply mul_le_mul_of_nonneg_left _ (toll_nn h.start h.finish Y p)
  simp only [residual,drop,restrict,propext (h.stable Y p ht)]
  by_cases hy : R Y
  · simp [flag_yes hy]
  simp [flag_no hy,sq_nonneg]

end Turn

end CoulombBEC
