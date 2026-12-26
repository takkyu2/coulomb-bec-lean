module

public import CoulombBEC.ChartAlgebra

/-!
# Scaled sums of derivatives with one distinguished coordinate
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

structure ScalePoint (N : ℕ) where
  side : ℝ
  hl : 0 < side
  pos : Torus N
  r : ℝ
  hr : 0 < r

variable {N : ℕ} {𝕂 : Type} [RCLike 𝕂] {U V : Torus N → 𝕂} {n : ℕ}

namespace ScalePoint

variable (x : ScalePoint N)

def size : ℕ → (Torus N → 𝕂) → ℝ
  | 0, U => ‖U x.pos‖
  | n+1, U => max ‖U x.pos‖ (x.r * ∑ a, size n (axisD x.side a U))

def mark (b : Axis N) : ℕ → (Torus N → 𝕂) → ℝ
  | 0, _ => 0
  | n+1, U => max (x.r * x.size n (axisD x.side b U))
      (x.r * ∑ a, mark b n (axisD x.side a U))

theorem val_le (n : ℕ) (U : Torus N → 𝕂) : ‖U x.pos‖ ≤ x.size n U := by
  cases n with
  | zero => exact le_rfl
  | succ n => rw [size]; exact le_max_left _ _

theorem size_nn (n : ℕ) (U : Torus N → 𝕂) : 0 ≤ x.size n U :=
  (norm_nonneg _).trans (x.val_le n U)

theorem mark_nn (a : Axis N) (n : ℕ) (U : Torus N → 𝕂) : 0 ≤ x.mark a n U := by
  cases n with
  | zero => exact le_rfl
  | succ n => rw [mark]; exact le_max_of_le_left (mul_nonneg x.hr.le (x.size_nn _ _))

theorem size_d (n : ℕ) (U : Torus N → 𝕂) :
    x.r * ∑ a, x.size n (axisD x.side a U) ≤ x.size (n+1) U := by
  rw [size]; exact le_max_right _ _

theorem mark_d (b : Axis N) (n : ℕ) (U : Torus N → 𝕂) :
    x.r * ∑ a, x.mark b n (axisD x.side a U) ≤ x.mark b (n+1) U := by
  rw [mark]; exact le_max_right _ _

theorem mark_first (b : Axis N) (n : ℕ) (U : Torus N → 𝕂) :
    x.r * x.size n (axisD x.side b U) ≤ x.mark b (n+1) U := by
  rw [mark]; exact le_max_left _ _

theorem mark_le (b : Axis N) (n : ℕ) (U : Torus N → 𝕂) : x.mark b n U ≤ x.size n U := by
  induction n generalizing U with
  | zero => exact x.size_nn 0 _
  | succ n ih =>
    rw [mark]
    refine (max_le ?_ ?_).trans (x.size_d n U)
    · exact mul_le_mul_of_nonneg_left (single_le_sum
        (f := fun a ↦ x.size n (axisD x.side a U)) (fun _ _ ↦ x.size_nn _ _) (mem_univ b)) x.hr.le
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ ↦ ih _) x.hr.le

theorem size_step (n : ℕ) (U : Torus N → 𝕂) : x.size n U ≤ x.size (n+1) U := by
  induction n generalizing U with
  | zero => exact x.val_le 1 U
  | succ n ih =>
    rw [size]
    exact max_le (x.val_le _ _) ((mul_le_mul_of_nonneg_left
      (sum_le_sum fun a _ ↦ ih (axisD x.side a U)) x.hr.le).trans (x.size_d _ _))

theorem mark_step (b : Axis N) (n : ℕ) (U : Torus N → 𝕂) :
    x.mark b n U ≤ x.mark b (n+1) U := by
  induction n generalizing U with
  | zero => exact x.mark_nn b 1 U
  | succ n ih =>
    rw [mark]
    exact max_le ((mul_le_mul_of_nonneg_left (x.size_step _ _) x.hr.le).trans
      (x.mark_first b _ _)) ((mul_le_mul_of_nonneg_left
        (sum_le_sum fun a _ ↦ ih (axisD x.side a U)) x.hr.le).trans (x.mark_d b _ _))

end ScalePoint

end CoulombBEC
