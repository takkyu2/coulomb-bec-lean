module

public import CoulombBEC.ExponentialAverages

/-!
# Small rates for the long rows, fixed exponential moments at actual overlaps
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

theorem full (hv : 0 ≤ v) (hu : v ≤ 1) (hc : 0 ≤ c)
    (hx : j.survey E (fun p ↦ exp (2*X p)) ≤ exp (2*a))
    (hy : j.survey E (fun p ↦ exp (2*Y p)) ≤ exp c) :
    j.survey E (fun p ↦ exp (v*X p+Y p)) ≤ 5*exp (v*a+c) := by
  have he := h.mono fun p ↦ Expense.fee_full (X p) (Y p) a hv hu
  rw [survey_scale,survey_add,survey_scale,survey_add,survey_scale] at he
  rw [exp_add,mul_left_comm]
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  have hh := mul_le_mul_of_nonneg_left hx (exp_pos (-(2*a))).le
  rw [← exp_add,neg_add_cancel,exp_zero] at hh
  linarith only [hh,h.mass,hy,one_le_exp_iff.mpr hc]

theorem full_rare (hv : 0 ≤ v) (hu : 2*v ≤ 1) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hx : j.survey E (fun p ↦ exp (2*X p)) ≤ exp (2*a))
    (hy : j.survey E (fun p ↦ exp (4*Y p)) ≤ exp c)
    {P : j.Path → Prop} (hp : j.event E P ≤ exp (-(2*w))) :
    j.survey E (fun p ↦ flag (P p) * exp (v*X p+Y p)) ≤
      6*exp (-w+(2*v*a+c)) := by
  have hy' : j.survey E (fun p ↦ exp (2*(2*Y p))) ≤ exp c := by
    simpa only [← mul_assoc,show (2:ℝ)*2=4 by norm_num] using hy
  have hf := h.full (by positivity : 0 ≤ 2*v) hu hc hx hy'
  have hq := h.occasion (X:=fun p ↦ v*X p+Y p) hp
  simp only [mul_add (2:ℝ),← mul_assoc (2:ℝ) v] at hq
  rw [exp_add (-w),mul_left_comm (6:ℝ)]
  refine hq.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  linarith only [hf,one_le_exp_iff.mpr (show 0 ≤ 2*v*a+c by positivity)]

theorem exp_pair
    (hx : j.survey E (fun p ↦ exp (2*X p)) ≤ exp a)
    (hy : j.survey E (fun p ↦ exp (2*Y p)) ≤ exp c)
    (ha : 0 ≤ a) (hc : 0 ≤ c) :
    j.survey E (fun p ↦ exp (X p+Y p)) ≤ 2*exp (a+c) := by
  have he (p) : exp (X p+Y p) ≤ exp (2*X p) + exp (2*Y p) := by
    rw [two_mul,two_mul,exp_add,exp_add,exp_add]
    nlinarith [sq_nonneg (exp (X p) - exp (Y p))]
  have hh := h.mono he
  rw [survey_add] at hh
  rw [two_mul]
  exact hh.trans (add_le_add (hx.trans (exp_le_exp.mpr (le_add_of_nonneg_right hc)))
    (hy.trans (exp_le_exp.mpr (le_add_of_nonneg_left ha))))

end Soft

end PathGrid

end CoulombBEC
