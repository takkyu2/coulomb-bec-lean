module

public import CoulombBEC.TransferBudget

/-!
# Cost after reversal under the two entropy inequalities
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

variable [Fintype A] {u v : A → ℝ} {R : Family N A → Prop} {M : ℝ}
    {c d : Tags N A} {a : Twins N A} {f : Family N A → ℝ}

structure Bill (R : Family N A → Prop) (u v : A → ℝ) (M : ℝ) (f : Family N A → ℝ)
    (c : Tags N A) (a : Twins N A) (d : Tags N A) : Prop where
  clamp : Clamp R u v M
  left : (𝔼 x,u x) = 1
  right : (𝔼 x,v x) = 1
  supported : Lives R f
  positive : ∀ Y i, 0 ≤ d Y i
  one : ∀ Y i, (c Y i)^2 ≤ d Y i
  two : ∀ Y i k, i ≠ k → (a Y i k)^2 ≤ d Y i + d Y k

omit [Fintype A] in
theorem tab_nn (hu : ∀ x, 0 ≤ u x) (hd : ∀ Y i, 0 ≤ d Y i) (Y : Family N A) :
    0 ≤ tab u d Y := Finset.expect_nonneg fun _ _ ↦ mul_nonneg (hu _) (hd ..)

theorem invoice_nn (hu : ∀ x, 0 ≤ u x) (hd : ∀ Y i, 0 ≤ d Y i) (f : Family N A → ℝ) :
    0 ≤ invoice u f d := Finset.expect_nonneg fun Y _ ↦ mul_nonneg (sq_nonneg _) (tab_nn hu hd Y)

omit [Fintype A] in
theorem table_cost (hu : ∀ x, 0 ≤ u x) (hd : ∀ Y i, 0 ≤ d Y i)
    (ha : ∀ Y i k, i ≠ k → (a Y i k)^2 ≤ d Y i + d Y k) (Y : Family N A) :
    table u (fun Z i k ↦ a Z i k ^ 2) Y ≤ 2*crowd u Y*tab u d Y := by
  calc
    _ ≤ 𝔼 i, 𝔼 k, (u (Y i)*(u (Y k)*d Y k) + u (Y i)*d Y i*u (Y k)) := by
      refine expect_le_expect fun i _ ↦ expect_le_expect fun k _ ↦ ?_
      have he : flag (k ≠ i) * a Y k i^2 ≤ d Y k + d Y i := by
        by_cases h : k ≠ i
        · rw [flag_yes h,one_mul]
          exact ha _ _ _ h
        rw [flag_no h,zero_mul]
        exact add_nonneg (hd ..) (hd ..)
      exact (mul_le_mul_of_nonneg_left he (mul_nonneg (hu (Y i)) (hu (Y k)))).trans_eq (by ring)
    _ = _ := by
      simp only [tab,crowd,expect_add_distrib,← mul_expect,← expect_mul]
      ring

end Turn

end CoulombBEC
