module

public import CoulombBEC.SurveySquare

/-!
# Elementary integration bounds for an unnormalised positive path weight
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ : ℝ} {j : PathGrid b τ} {E : j.Tilt}
    {a v c w : ℝ} {X Y : j.Path → ℝ}

namespace Soft

variable (h : j.Soft E)

include h

theorem small (hv : 0 ≤ v) (hu : v ≤ 1) (ha : 1 ≤ a)
    (hx : j.survey E (fun p ↦ exp (X p)) ≤ exp a) :
    j.survey E (fun p ↦ exp (v*X p)-1) ≤ 3*v*a * exp (v*a) := by
  have he := h.mono fun p ↦ Expense.fee_small (X p) a hv hu
  rw [survey_scale,survey_add,survey_const,survey_scale] at he
  refine he.trans ?_
  rw [mul_comm (3*v*a)]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have hh := mul_le_mul_of_nonneg_left hx (mul_nonneg hv (exp_pos (-a)).le)
  rw [mul_assoc v _ (exp a),← exp_add,neg_add_cancel,exp_zero,mul_one] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left h.mass (mul_nonneg hv (zero_le_one.trans ha)),
    mul_le_mul_of_nonneg_left ha hv]

theorem occasion {P : j.Path → Prop} (hp : j.event E P ≤ exp (-(2*w))) :
    j.survey E (fun p ↦ flag (P p)*exp (X p)) ≤
      exp (-w) * (1 + j.survey E (fun p ↦ exp (2*X p))) := by
  have he := h.mono fun p ↦ Expense.flagged (P p) (X p) w
  rw [survey_scale,survey_add,survey_scale] at he
  refine he.trans (mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (exp_pos _).le)
  exact (mul_le_mul_of_nonneg_left hp (exp_pos (2*w)).le).trans_eq
    (by rw [← exp_add,add_neg_cancel,exp_zero])

end Soft

end PathGrid

end CoulombBEC
