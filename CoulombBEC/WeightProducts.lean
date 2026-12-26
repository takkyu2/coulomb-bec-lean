module

public import CoulombBEC.WeightSums

/-!
# Dimension-free product laws for the scaled derivative sums
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {𝕂 : Type} [RCLike 𝕂] {U V : Torus N → 𝕂} {n : ℕ}

namespace ScalePoint

variable (x : ScalePoint N)

theorem size_mul (hu : BoxSmooth x.side U) (hv : BoxSmooth x.side V) (n : ℕ) :
    x.size n (U*V) ≤ 2^n * (x.size n U * x.size n V) := by
  induction n generalizing U V with
  | zero => simp [size,norm_mul]
  | succ n ih =>
    rw [size]
    refine max_le ?_ ?_
    · rw [Pi.mul_apply,norm_mul]
      exact (mul_le_mul (x.val_le _ _) (x.val_le _ _) (norm_nonneg _) (x.size_nn _ _)).trans
        (le_mul_of_one_le_left (mul_nonneg (x.size_nn _ _) (x.size_nn _ _))
          (one_le_pow₀ (by norm_num)))
    have hx (a : Axis N) : x.size n (axisD x.side a (U*V)) ≤
        2^n * (x.size n (axisD x.side a U) * x.size (n+1) V +
         x.size (n+1) U * x.size n (axisD x.side a V)) := by
      rw [hu.d_mul hv x.hl,mul_add]
      refine (x.size_add ((hu.d a).mul hv) (hu.mul (hv.d a)) n).trans ?_
      exact add_le_add ((ih (hu.d a) hv).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (x.size_step _ _) (x.size_nn _ _)) (by positivity)))
        ((ih hu (hv.d a)).trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (x.size_step _ _) (x.size_nn _ _)) (by positivity)))
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun a _ ↦ hx a) x.hr.le).trans ?_
    rw [← mul_sum,sum_add_distrib,← sum_mul,← mul_sum,pow_succ]
    have hu1 := x.size_nn (n+1) U
    have := x.size_nn (n+1) V
    linear_combination 2^n * x.size (n+1) V * x.size_d n U +
      2^n * x.size (n+1) U * x.size_d n V

theorem mark_mul (hu : BoxSmooth x.side U) (hv : BoxSmooth x.side V) (b : Axis N) (n : ℕ) :
    x.mark b n (U*V) ≤
      2^n * (x.mark b n U * x.size n V + x.size n U * x.mark b n V) := by
  induction n generalizing U V with
  | zero => simp [mark]
  | succ n ih =>
    rw [mark]
    have hu' := x.size_nn (n+1) U
    have hv' := x.size_nn (n+1) V
    have hmu := x.mark_nn b (n+1) U
    have hmv := x.mark_nn b (n+1) V
    apply max_le
    · rw [hu.d_mul hv x.hl]
      have he := (x.size_add ((hu.d b).mul hv) (hu.mul (hv.d b)) n).trans
        (add_le_add (x.size_mul (hu.d b) hv n) (x.size_mul hu (hv.d b) n))
      refine (mul_le_mul_of_nonneg_left he x.hr.le).trans ?_
      have hv₀ := x.size_nn n V
      have hu₀ := x.size_nn n U
      rw [pow_succ]
      linear_combination
        2^n * x.size n V * x.mark_first b n U + 2^n * x.size n U * x.mark_first b n V +
        2^n * x.mark b (n+1) U * x.size_step n V + 2^n * x.mark b (n+1) V * x.size_step n U +
        2^n * x.size (n+1) V * hmu + 2^n * x.size (n+1) U * hmv
    have hx (a : Axis N) := (x.mark_add ((hu.d a).mul hv) (hu.mul (hv.d a)) b n).trans
      (add_le_add (ih (hu.d a) hv) (ih hu (hv.d a)))
    simp_rw [hu.d_mul hv x.hl]
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun a _ ↦ hx a) x.hr.le).trans ?_
    simp only [sum_add_distrib,← mul_sum,← sum_mul,pow_succ]
    have hv₀ := x.size_nn n V
    have hu₀ := x.size_nn n U
    have hm₁ := x.mark_nn b n U
    have hm₂ := x.mark_nn b n V
    linear_combination 2^n * x.size n V * x.mark_d b n U + 2^n * x.size n U * x.mark_d b n V +
      2^n * x.mark b n U * x.size_d n V + 2^n * x.mark b n V * x.size_d n U +
      2^n * x.mark b (n+1) U * x.size_step n V + 2^n * x.mark b (n+1) V * x.size_step n U +
      2^n * x.size (n+1) U * x.mark_step b n V + 2^n * x.size (n+1) V * x.mark_step b n U

end ScalePoint

end CoulombBEC
