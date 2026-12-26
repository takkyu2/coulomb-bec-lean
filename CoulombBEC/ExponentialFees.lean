module

public import CoulombBEC.RecordResidue

/-!
# Elementary exponential estimates that preserve a vanishing prefactor
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Expense

variable {v a c : ℝ}

theorem convex (x : ℝ) (hv : 0 ≤ v) (hu : v ≤ 1) :
    exp (v*x) ≤ 1 + v * exp x := by
  simpa using exp_subaverage (I:=Unit) (w:=fun _ ↦ v) (fun _ ↦ hv)
    (by simpa using hu) (fun _ ↦ x)

theorem cutoff (x a : ℝ) (hv : 0 ≤ v) (hu : v ≤ 1) :
    exp (v*x) ≤ exp (v*a) * (1 + v * exp (-a) * exp x) := by
  have he := mul_le_mul_of_nonneg_left (convex (-a+x) hv hu) (exp_pos (v*a)).le
  rw [← exp_add,exp_add (-a),← mul_assoc v] at he
  convert he using 2
  ring

theorem fee_small (x a : ℝ) (hv : 0 ≤ v) (hu : v ≤ 1) :
    exp (v*x)-1 ≤ exp (v*a) * (v*a + v * exp (-a) * exp x) := by
  have hh := exp_affine_lower 0 (v*a)
  rw [exp_zero] at hh
  linarith only [cutoff x a hv hu,hh]

theorem fee_full (x y a : ℝ) (hv : 0 ≤ v) (hu : v ≤ 1) :
    exp (v*x+y) ≤ exp (v*a) * (1 + 2*exp (2*y) + exp (-(2*a))*exp (2*x)) := by
  rw [exp_add]
  refine (mul_le_mul_of_nonneg_right (cutoff x a hv hu) (exp_pos _).le).trans ?_
  rw [mul_assoc,show -(2*a) = -a + -a by ring,two_mul y,two_mul x,exp_add,exp_add,exp_add]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have hx : 0 ≤ exp (-a)*exp x * exp y := by positivity
  linarith only [sq_nonneg (exp y - 1),sq_nonneg (exp (-a)*exp x - exp y),
    mul_le_of_le_one_left hx hu,sq_nonneg (exp (-a)*exp x),sq_nonneg (exp y)]

theorem flagged (P : Prop) (x a : ℝ) :
    flag P * exp x ≤ exp (-a) * (exp (2*a) * flag P + exp (2*x)) := by
  by_cases h : P
  · rw [flag_yes h,one_mul,mul_one]
    have hh : exp a * exp x ≤ exp (2*a) + exp (2*x) := by
      rw [two_mul,two_mul,exp_add,exp_add]
      nlinarith [sq_nonneg (exp a-exp x)]
    exact (show exp x = exp (-a) * (exp a * exp x) by
      rw [← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul]).le.trans
        (mul_le_mul_of_nonneg_left hh (exp_pos _).le)
  rw [flag_no h,zero_mul,mul_zero,zero_add]
  positivity

end Expense

end CoulombBEC
