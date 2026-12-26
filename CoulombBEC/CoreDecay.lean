module

public import CoulombBEC.ShortFourier

/-!
# Arbitrary polynomial decay and weighted continuity of the smooth multiplier
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

def tailProfile (R : ℝ) (m : ℕ) := evenProfile m (deriv (deriv (cutProfile R)))
def tailCost (R : ℝ) (m : ℕ) :=
  1 + coreMass (tailProfile R m) / (4*π) + coreSlope (tailProfile R m) / (4*π)

variable {R : ℝ}

theorem coreTail_even (R : ℝ) (k : Space) : coreTail R (-k) = coreTail R k := by
  simp only [coreTail,radTransform,inner_neg_right,cos_neg]

theorem tailCost_pos (R : ℝ) (m : ℕ) : 0 < tailCost R m := by
  unfold tailCost coreMass coreSlope
  positivity

theorem coreTail_power (hR : 0 < R) (m : ℕ) (k : Space) :
    (-‖k‖^2)^m * coreTail R k = radTransform (tailProfile R m) k / (4*π) := by
  rw [tailProfile,(cut_flat hR).away.next.iterate,coreTail,mul_div_assoc]

theorem coreTail_bound (hR : 0 < R) (m : ℕ) (k : Space) :
    ‖k‖^(2*m) * |coreTail R k| ≤ tailCost R m := by
  have he := congrArg abs (coreTail_power hR m k)
  rw [abs_mul,abs_pow,abs_neg,abs_of_nonneg (sq_nonneg _),← pow_mul,abs_div,
    abs_of_pos (by positivity : 0 < 4*π)] at he
  rw [he,tailCost]
  have hf : CoreRegular (tailProfile R m) := ((cut_flat hR).away.next.even m).core
  refine (div_le_div_of_nonneg_right (hf.bound k) (by positivity : 0 ≤ 4*π)).trans ?_
  have hh : 0 ≤ coreSlope (tailProfile R m) / (4*π) := by unfold coreSlope; positivity
  linarith only [hh]

theorem coreTail_lip (hR : 0 < R) (m : ℕ) (k l : Space) :
    |‖k‖^(2*m) * coreTail R k - ‖l‖^(2*m) * coreTail R l| ≤ tailCost R m * ‖k-l‖ := by
  have he := congrArg abs (congrArg₂ (· - ·) (coreTail_power hR m k) (coreTail_power hR m l))
  simp only [neg_eq_neg_one_mul (‖k‖^2),neg_eq_neg_one_mul (‖l‖^2),mul_pow,← pow_mul,
    mul_assoc,← mul_sub,abs_mul,abs_pow (-1:ℝ),abs_neg,abs_one,one_pow,one_mul,
    ← sub_div,abs_div,abs_of_pos (by positivity : 0 < 4*π)] at he
  rw [he,tailCost]
  have hf : CoreRegular (tailProfile R m) := ((cut_flat hR).away.next.even m).core
  refine (div_le_div_of_nonneg_right (hf.lipschitz k l) (by positivity : 0 ≤ 4*π)).trans ?_
  rw [mul_div_right_comm]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact le_add_of_nonneg_left (by unfold coreMass; positivity)

end CoulombBEC
