module

public import CoulombBEC.StepEstimate
public import CoulombBEC.Dominated

/-!
# Difference quotients for exponentials with only an upper bound on the rate
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real
variable {s y B : ℝ}

def shortTime (t : ℝ) := min 1 (max t 0)
def expSlope (s y : ℝ) := s⁻¹*(Real.exp (s*y) - 1)

theorem shortTime_nn (t : ℝ) : 0 ≤ shortTime t := le_min zero_le_one (le_max_right ..)
theorem shortTime_le (t : ℝ) : shortTime t ≤ 1 := min_le_left ..
theorem shortTime_eq : ∀ᶠ t in 𝓝[>] (0:ℝ), shortTime t = t := by
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds zero_lt_one).filter_mono
    nhdsWithin_le_nhds] with t ht he
  rw [shortTime,max_eq_left (le_of_lt ht),min_eq_right he.le]

theorem shortTime_zero : Tendsto shortTime (𝓝[>] 0) (𝓝 0) :=
  (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).congr'
    (shortTime_eq.mono fun _ h ↦ h.symm)

theorem expSlope_limit (y : ℝ) : Tendsto (fun t ↦ expSlope t y) (𝓝[>] 0) (𝓝 y) := by
  have hd : HasDerivAt (fun t ↦ Real.exp (t*y)) y 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const y).exp
  simpa [expSlope,smul_eq_mul] using (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
    (nhdsGT_le_nhdsNE 0)

theorem short_rate_le (hy : y ≤ B) (hs : 0 ≤ s) (ht : s ≤ 1) :
    Real.exp (s*y) ≤ Real.exp |B| :=
  Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left (hy.trans (le_abs_self _)) hs).trans
    (mul_le_of_le_one_left (abs_nonneg _) ht))

theorem expSlope_bound (hy : y ≤ B) (hs : 0 ≤ s) (ht : s ≤ 1) :
    |expSlope s y| ≤ Real.exp |B| * |y| := by
  rcases hs.eq_or_lt with he|he
  · subst s; simp [expSlope]; positivity
  have h₀ := (le_abs_self y)
  have h₁ := short_rate_le hy he.le ht
  have h₂ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(s*y))) (Real.exp_pos (s*y)).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h₂
  rw [expSlope,inv_mul_eq_div,abs_div,abs_of_pos he,div_le_iff₀ he,abs_le]
  have hm := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left h₀ (Real.exp_pos (s*y)).le).trans
      (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _))) he.le
  have hn := mul_le_mul_of_nonneg_right ((neg_le_abs y).trans
    (le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (abs_nonneg B)))) he.le
  constructor
  · linarith only [hn,Real.add_one_le_exp (s*y)]
  linarith only [hm,h₂]

end CoulombBEC
