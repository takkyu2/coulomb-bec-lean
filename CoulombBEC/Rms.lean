module

public import CoulombBEC.MatrixTransfer

/-!
# Root mean squares and linear propagation on finite probability spaces
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {A : Type} [Fintype A] {f g : A → ℝ} {k : A → A → ℝ} {c : ℝ}

theorem rms_nn (f : A → ℝ) : 0 ≤ rms f := sqrt_nonneg _

theorem rms_sq (f : A → ℝ) : rms f ^ 2 = 𝔼 a, f a ^ 2 :=
  sq_sqrt (Finset.expect_nonneg fun _ _ ↦ sq_nonneg _)

@[simp] theorem rms_zero : rms (0 : A → ℝ) = 0 := by simp [rms]

theorem rms_cs (f g : A → ℝ) : |𝔼 x, f x * g x| ≤ rms f * rms g := by
  apply le_of_sq_le_sq _ (mul_nonneg (rms_nn _) (rms_nn _))
  rw [sq_abs,mul_pow,rms_sq,rms_sq,expect_eq_sum_div_card,expect_eq_sum_div_card,
    expect_eq_sum_div_card,div_pow,div_mul_div_comm,← sq]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)

theorem rms_add (f g : A → ℝ) : rms (f+g) ≤ rms f + rms g := by
  apply le_of_sq_le_sq _ (add_nonneg (rms_nn _) (rms_nn _))
  rw [rms_sq,add_sq,rms_sq,rms_sq]
  simp only [Pi.add_apply,add_sq,expect_add_distrib]
  gcongr
  simp_rw [mul_assoc,← mul_expect]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (rms_cs f g)) zero_le_two

theorem rms_triangle (f g h : A → ℝ) : rms (f-h) ≤ rms (f-g) + rms (g-h) := by
  simpa only [sub_add_sub_cancel] using rms_add (f-g) (g-h)

theorem rms_mul_bound (f : A → ℝ) (hg : ∀ x, |g x| ≤ c) (hc : 0 ≤ c) :
    rms (fun x ↦ g x * f x) ≤ c * rms f := by
  apply le_of_sq_le_sq _ (mul_nonneg hc (rms_nn _))
  rw [rms_sq,mul_pow,rms_sq,mul_expect]
  refine expect_le_expect fun x _ ↦ ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hg x) 2) (sq_nonneg _)

theorem matAvg_sub (k : A → A → ℝ) (f g : A → ℝ) :
    matAvg k (f-g) = matAvg k f - matAvg k g := by
  funext x
  simp only [matAvg,Pi.sub_apply,mul_sub,expect_sub_distrib]

theorem MatrixCap.diff (h : MatrixCap k c) (f g : A → ℝ) :
    rms (matAvg k f - matAvg k g) ≤ c * rms (f-g) := by
  rw [← matAvg_sub]
  exact h _

theorem rms_defect {s ε : ℝ} (h : MatrixCap k (exp s)) (hs : 0 ≤ s)
    (he : 0 ≤ ε) (hf : rms (matAvg k f - f) ≤ s*ε) (n : ℕ) :
    rms ((matAvg k)^[n] f - f) ≤ exp (n*s)*(n*s*ε) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine (rms_triangle _ (matAvg k f) _).trans
      ((add_le_add ((h.diff _ _).trans (mul_le_mul_of_nonneg_left ih (exp_pos _).le)) hf).trans ?_)
    have hh := mul_le_mul_of_nonneg_right
      (one_le_exp (show 0 ≤ ((n:ℝ)+1)*s by positivity)) (mul_nonneg hs he)
    rw [← mul_assoc,← exp_add,Nat.cast_add,Nat.cast_one,show s + n*s = ((n:ℝ)+1)*s by ring]
    linarith only [hh]

theorem rms_abs (f : A → ℝ) : rms (fun x ↦ |f x|) = rms f := by simp [rms]

theorem rms_congr {f g : A → ℝ} (he : ∀ x, |f x| = |g x|) : rms f = rms g := by
  rw [← rms_abs f,funext he,rms_abs]

theorem rms_sub_swap (f g : A → ℝ) : rms (f-g) = rms (g-f) :=
  rms_congr fun x ↦ abs_sub_comm (f x) (g x)

end CoulombBEC
