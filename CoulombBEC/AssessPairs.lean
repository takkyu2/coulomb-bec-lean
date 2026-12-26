module

public import CoulombBEC.WeightedShort

/-!
# The off-diagonal table is bounded by the squared weighted label sum
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

variable {X : Type} [Fintype X]

theorem assess_product (r : X → ℝ) (ζ : X → Fin N → ℝ) (w : Fin N → ℝ) :
    assess r (fun x ↦ (∑ i, w i * ζ x i)^2) =
      ∑ i, ∑ k, w i*w k*assess r (fun x ↦ ζ x k * ζ x i) := by
  simp only [sq]
  rw [assess_mix]
  refine sum_congr rfl fun i _ ↦ ?_
  have he : assess r (fun x ↦ (∑ k, w k * ζ x k)*ζ x i) =
      ∑ k, w k*assess r (fun x ↦ ζ x k * ζ x i) := by
    simp only [sum_mul,mul_assoc]
    rw [assess_sum r (fun k x ↦ w k * (ζ x k * ζ x i)) univ]
    exact sum_congr rfl fun _ _ ↦ assess_mul ..
  rw [he,mul_sum]
  exact sum_congr rfl fun _ _ ↦ (mul_assoc ..).symm

theorem table_le {r : X → ℝ} (hr : ∀ x, 0 ≤ r x) (ζ : X → Fin N → ℝ)
    (u : A → ℝ) (a : Twins N A) (Y : Family N A)
    (ha : ∀ k i, a Y k i = assess r (fun x ↦ ζ x k * ζ x i)) :
    table u a Y ≤ assess r (fun x ↦ (∑ i, u (Y i) * ζ x i)^2) / N / N := by
  rw [assess_product r ζ (fun i ↦ u (Y i))]
  simp only [table,expect_eq_sum_div_card,card_univ,Fintype.card_fin,← sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun i _ ↦ sum_le_sum fun k _ ↦ ?_
  rw [ha]
  by_cases h : k ≠ i
  · rw [flag_yes h,one_mul]
  replace h := not_not.mp h
  subst k
  rw [flag_no (by simp : ¬i ≠ i),zero_mul,mul_zero]
  exact mul_nonneg (mul_self_nonneg _) (Finset.expect_nonneg fun x _ ↦
    mul_nonneg (hr _) (mul_self_nonneg _))

end Turn

end CoulombBEC
