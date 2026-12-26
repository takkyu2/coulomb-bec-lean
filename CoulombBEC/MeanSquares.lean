module

public import CoulombBEC.TransverseResidual

/-!
# Quadratic inequalities for weighted averages on finite sets
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {A : Type} [Fintype A]

theorem mean_square_le (w : A → ℝ) (hw : ∀ a, 0 ≤ w a) (f : A → ℝ) :
    (𝔼 a, w a * f a)^2 ≤ (𝔼 a, w a) * (𝔼 a, w a * (f a)^2) := by
  have he := pow_le_pow_left₀ (abs_nonneg _) (rms_cs (fun a ↦ √(w a))
    (fun a ↦ √(w a) * f a)) 2
  rw [sq_abs,mul_pow,rms_sq,rms_sq] at he
  simpa only [← mul_assoc,mul_self_sqrt (hw _),mul_pow,sq_sqrt (hw _)] using he

theorem mean_cs (f g : A → ℝ) :
    (𝔼 a, f a * g a)^2 ≤ (𝔼 a, (f a)^2) * (𝔼 a, (g a)^2) := by
  simpa only [sq_abs,mul_pow,rms_sq] using pow_le_pow_left₀ (abs_nonneg _) (rms_cs f g) 2

theorem mean_sq_le [Nonempty A] (f : A → ℝ) : (𝔼 a, f a)^2 ≤ 𝔼 a, (f a)^2 := by
  simpa only [one_mul,Finset.expect_const univ_nonempty] using mean_square_le
    (fun _ ↦ 1) (fun _ ↦ zero_le_one) f

theorem mean_diff_sq (f g : A → ℝ) :
    (𝔼 a, (f a + g a)^2) ≤ 2*(𝔼 a, f a^2) + 2*(𝔼 a, g a^2) := by
  rw [mul_expect,mul_expect,← expect_add_distrib]
  exact expect_le_expect fun a _ ↦ by linarith only [sq_nonneg (f a - g a)]

theorem rms_pair_le {f g : A → ℝ} {x y : ℝ} (hf : rms f ≤ x) (hg : rms g ≤ y) :
    (𝔼 a, f a * g a) ≤ x * y :=
  (le_abs_self _).trans ((rms_cs _ _).trans (mul_le_mul hf hg (rms_nn g) ((rms_nn f).trans hf)))

theorem rms_of_square {f : A → ℝ} {x : ℝ} (hx : 0 ≤ x) (h : (𝔼 a, f a^2) ≤ x^2) :
    rms f ≤ x := by
  exact le_of_sq_le_sq (by rw [rms_sq]; exact h) hx

end CoulombBEC
