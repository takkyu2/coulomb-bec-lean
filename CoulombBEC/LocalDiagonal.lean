module

public import CoulombBEC.LocalMultiplier

/-!
# Equal-label variation costs only the peak weight divided by the number of labels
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

theorem tally_diagonal (hu : (𝔼 x, u x) = 1) (Y : Family N A) (q : Move N A) :
    (𝔼 p, flag (p.1 = q.1)*toll u u Y p) = u (Y q.1) / N := by
  rw [avg_pair]
  simp only [toll,← mul_expect,hu,mul_one]
  rw [expect_eq_sum_div_card,card_univ,Fintype.card_fin]
  congr 1
  rw [sum_eq_single q.1]
  · rw [flag_yes rfl,one_mul]
  · intro i _ hi
    rw [flag_no hi,zero_mul]
  simp

omit [Fintype A] in
theorem Adapted.term (ha : Adapted u a δ c) (hu : ∀ x, 0 ≤ u x)
    (Y : Family N A) (p : Move N A) :
    |toll u u Y p * a Y p| ≤ toll u u Y p * δ := by
  by_cases hp : toll u u Y p = 0
  · simp [hp]
  rw [abs_mul,abs_of_nonneg (toll_nn hu hu Y p)]
  exact mul_le_mul_of_nonneg_left (ha.small _ _ hp) (toll_nn hu hu _ _)

omit [Fintype A] in
theorem Adapted.step (ha : Adapted u a δ c) (hu : ∀ x, 0 ≤ u x)
    (Y : Family N A) (p q : Move N A) :
    |toll u u Y p * a Y p - toll u u (change Y q) p * a (change Y q) p| ≤
      toll u u Y p*c + (flag (p.1 = q.1)*toll u u Y p*δ +
        flag (p.1 = q.1)*toll u u (change Y q) p*δ) := by
  by_cases hi : p.1 = q.1
  · rw [flag_yes hi,one_mul,one_mul]
    exact (abs_sub _ _).trans ((add_le_add (ha.term hu Y p) (ha.term hu (change Y q) p)).trans
      (le_add_of_nonneg_left (mul_nonneg (toll_nn hu hu Y p) ha.variation)))
  have he : toll u u (change Y q) p = toll u u Y p := by rw [toll,fixed hi,toll]
  simp only [flag_no hi,zero_mul,add_zero,he]
  rw [← mul_sub,abs_mul,
    abs_of_nonneg (toll_nn hu hu Y p)]
  by_cases hp : toll u u Y p = 0
  · simp [hp]
  exact mul_le_mul_of_nonneg_left (ha.second _ _ _ hi hp) (toll_nn hu hu Y p)

end Turn

end CoulombBEC
