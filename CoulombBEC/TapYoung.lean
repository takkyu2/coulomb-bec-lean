module

public import CoulombBEC.VariationTaps

/-!
# A local bound on the dual norm of the differentiated sink
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {I J : Type} [Fintype I] [Fintype J] {P : J → J → ℝ}
    {a : I → ℝ} {r : I → J → ℝ} {f h g v : J → ℝ}
variable {a' : I → ℝ} {r' : I → J → ℝ} {B : ℝ}

omit [Fintype I] in
theorem tapShift_sq (hh : ∀ y, 0 ≤ h y) (r r' : I → J → ℝ) (i : I) :
    tapShift r r' h i ^ 2 ≤ 4 * tapValue r h i * tapValue r' h i := by
  have he (y) : 2 * r i y * r' i y * h y =
      2 * ((r i y * Real.sqrt (h y)) * (r' i y * Real.sqrt (h y))) := by
    rw [mul_mul_mul_comm (r i y),← pow_two,Real.sq_sqrt (hh y)]
    ring
  simp only [tapShift,he,← mul_sum,mul_pow _ _ 2,show (2:ℝ)^2=4 by norm_num]
  rw [mul_assoc (4:ℝ)]
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun y ↦ r i y * Real.sqrt (h y))
    (fun y ↦ r' i y * Real.sqrt (h y))
  simp only [mul_pow,fun y ↦ Real.sq_sqrt (hh y)] at hc
  exact mul_le_mul_of_nonneg_left hc (by norm_num)

theorem force_cross {b c H D h S w B : ℝ} (hp : 0 < B) (hh : 0 < H)
    (hz : b ≠ 0 → H ≤ B*h) (hs : S^2 ≤ 4*H*D) :
    -4 * ((2*b*c*H + b^2*S) * w) ≤
      b^2*h*w^2 + 32*B*(c^2*H + b^2*D) := by
  by_cases hb : b = 0
  · subst b
    simp only [mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),zero_add,add_zero]
    positivity
  apply (mul_le_mul_iff_right₀ (show 0 < 2*B*H by positivity)).mp
  linarith only [sq_nonneg (b*w*H + 8*B*c*H),
    mul_nonneg (sq_nonneg b) (sq_nonneg (w*H+4*B*S)),
    mul_le_mul_of_nonneg_left hs (show 0 ≤ 16*B^2*b^2 by positivity),
    mul_le_mul_of_nonneg_left (hz hb) (show 0 ≤ 2*H*b^2*w^2 by positivity)]

omit [Fintype I] in
theorem jointShift_sq (ha : ∀ i, ∑ z, r i z^2 = 1) (a a' : I → ℝ) (r' : I → J → ℝ)
    (i : I) :
    ∑ y, jointShift a a' r r' i y ^ 2 ≤ 2*(a' i^2 + a i^2 * ∑ y, r' i y^2) := by
  have he (y) : jointShift a a' r r' i y ^ 2 ≤
      2 * (a' i^2 * r i y^2 + a i^2 * r' i y^2) := by
    unfold jointShift
    linarith only [sq_nonneg (a' i*r i y - a i*r' i y)]
  simpa only [← mul_sum,sum_add_distrib,ha,mul_one] using sum_le_sum (s:=univ) fun y _ ↦ he y

end CoulombBEC
