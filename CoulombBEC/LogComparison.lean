module

public import CoulombBEC.SliceSquare
public import CoulombBEC.BothHalves

/-!
# A linear loss in the logarithmic upper bound of a density
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {A : Type} [Fintype A] {H w q : A → ℝ} {U c : ℝ}

theorem density_log {u v t : ℝ} (hu : 0 ≤ u) (hc : u ≤ exp U * v) (ht : 0 < t) :
    u * log t ≤ U*u + v*t := by
  have hp := log_le_sub_one_of_pos (div_pos ht (exp_pos U))
  rw [log_div ht.ne' (exp_pos _).ne',log_exp] at hp
  have h := mul_le_mul_of_nonneg_left hp hu
  have hh : u * (t / exp U) ≤ v*t := by
    rw [← mul_div_assoc,div_le_iff₀ (exp_pos _)]
    linarith only [mul_le_mul_of_nonneg_right hc ht.le]
  linarith only [h,hh,hu]

theorem integral_log_le (hq : ∀ x, 0 ≤ q x) (hu : ∀ x, q x ≤ exp U * w x)
    (ht : ∀ x, 0 < H x) (he : (𝔼 x, w x * H x) ≤ c) :
    (𝔼 x, q x * log (H x)) ≤ U * (𝔼 x, q x) + c := by
  have h := expect_le_expect (s:=univ) (fun x _ ↦ density_log (hq x) (hu x) (ht x))
  rw [expect_add_distrib,← mul_expect] at h
  exact h.trans (add_le_add le_rfl he)

theorem integral_cap_le (hu : ∀ x, q x ≤ exp U * w x) (ht : ∀ x, 0 ≤ H x)
    (he : (𝔼 x, w x * H x) ≤ c) :
    (𝔼 x, q x * H x) ≤ exp U * c := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (exp_pos _).le)
  rw [mul_expect]
  refine expect_le_expect fun x _ ↦ ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hu x) (ht _)

end CoulombBEC
