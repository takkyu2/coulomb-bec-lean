module

public import CoulombBEC.FlaggedExpense

/-!
# Products from summing the hit sets, with the empty term available for subtraction
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Expense

variable {α : Type} {x : ℝ}

theorem subsets (S : Finset α) (hx : 0 ≤ x) :
    (∑ H ∈ S.powerset, x^H.card) ≤ exp (x*S.card) := by
  have he (H : Finset α) : x^H.card = ∏ _i ∈ H, x := by rw [prod_const]
  simp_rw [he]
  rw [← prod_one_add,prod_const, mul_comm,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) _

theorem hits [DecidableEq α] (S : Finset α) (hx : 0 ≤ x) :
    (∑ H ∈ S.powerset.erase ∅, x^H.card) ≤ x*S.card * exp (x*S.card) := by
  have he := subsets S hx
  rw [← add_sum_erase _ _ (mem_powerset.mpr (empty_subset _)),card_empty,pow_zero] at he
  have hh := exp_affine_lower 0 (x*S.card)
  rw [exp_zero] at hh
  linarith only [he,hh]

theorem exp_sub_one (x : ℝ) : exp x - 1 ≤ x * exp x := by
  have he := exp_affine_lower 0 x
  rw [exp_zero] at he
  linarith only [he]

theorem charge {y f a : ℝ} {q : ℕ} (hx : 0 ≤ x)
    (hy : y ≤ 6*exp (f+a*q)) :
    y*x^q ≤ 6*exp f * (exp a*x)^q := by
  refine (mul_le_mul_of_nonneg_right hy (pow_nonneg hx q)).trans_eq ?_
  rw [exp_add,mul_comm a,Real.exp_nat_mul,mul_pow]
  ring

end Expense

end CoulombBEC
