module

public import CoulombBEC.FaceDirichlet

/-!
# Averaging a bounded multiplier over tagged jumps
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

variable [Fintype A] {u : A → ℝ} {R : Family N A → Prop} {M : ℝ} {f : Family N A → ℝ}

def mult (u : A → ℝ) (a : Kernel N A) (Y : Family N A) :=
  𝔼 p, toll u u Y p * a Y p

def residual (f : Family N A → ℝ) (a : Kernel N A) (Y : Family N A) (p : Move N A) :=
  drop f Y p - a Y p*f Y

def errorMean (u : A → ℝ) (f : Family N A → ℝ) (a : Kernel N A) :=
  edge u u (fun Y p ↦ (residual f a Y p)^2)

structure Adapted (u : A → ℝ) (a : Kernel N A) (δ c : ℝ) : Prop where
  nn : 0 ≤ δ
  variation : 0 ≤ c
  small : ∀ Y p, toll u u Y p ≠ 0 → |a Y p| ≤ δ
  second : ∀ Y p q, p.1 ≠ q.1 → toll u u Y p ≠ 0 →
    |a Y p - a (change Y q) p| ≤ c

variable {a : Kernel N A} {δ c : ℝ}

theorem abs_avg (f : A → ℝ) : |𝔼 x, f x| ≤ 𝔼 x, |f x| := by
  simp only [expect_eq_sum_div_card,abs_div,Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) (by positivity)

theorem Adapted.avg (ha : Adapted u a δ c) (h : Cut R u u M)
    (hu : (𝔼 x, u x) = 1) (Y : Family N A) (hy : R Y) :
    |mult u a Y| ≤ M*δ := by
  have he : (𝔼 p, toll u u Y p * δ) ≤ M*δ := by
    rw [← expect_mul]
    change total (toll u u) _ * _ ≤ _
    rw [total_toll,hu,mul_one]
    exact mul_le_mul_of_nonneg_right (h.cap₁ _ hy) ha.nn
  apply le_trans _ he
  apply (abs_avg _).trans
  refine expect_le_expect fun p _ ↦ ?_
  by_cases ht : toll u u Y p = 0
  · simp [ht]
  rw [abs_mul,abs_of_nonneg (toll_nn h.start h.finish ..)]
  exact mul_le_mul_of_nonneg_left (ha.small _ _ ht) (toll_nn h.start h.finish ..)

end Turn

end CoulombBEC
