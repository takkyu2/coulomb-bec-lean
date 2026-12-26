module

public import CoulombBEC.WeightScales

/-!
# Decreasing the length scale gains one power in each distinguished derivative
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {𝕂 : Type} [RCLike 𝕂] {U V : Torus N → 𝕂} {n : ℕ}

namespace ScalePoint

variable (x : ScalePoint N)

def atRadius {s : ℝ} (h : 0 < s) : ScalePoint N := ⟨x.side,x.hl,x.pos,s,h⟩

theorem size_radius {s : ℝ} (hs : 0 < s) (hr : x.r ≤ s) (n : ℕ) (U : Torus N → 𝕂) :
    x.size n U ≤ (x.atRadius hs).size n U := by
  induction n generalizing U with
  | zero => exact le_rfl
  | succ n ih =>
    rw [size]
    exact max_le ((x.atRadius hs).val_le _ _)
      ((mul_le_mul hr (sum_le_sum fun _ _ ↦ ih _) (sum_nonneg fun _ _ ↦ x.size_nn _ _) hs.le).trans
        ((x.atRadius hs).size_d _ _))

theorem mark_radius {s : ℝ} (hs : 0 < s) (hr : x.r ≤ s) (b : Axis N) (n : ℕ)
    (U : Torus N → 𝕂) : x.mark b n U ≤ x.r/s * (x.atRadius hs).size n U := by
  have h := x.hr
  cases n with
  | zero =>
    rw [mark]
    exact mul_nonneg (by positivity) ((x.atRadius hs).size_nn _ _)
  | succ n =>
    rw [mark,div_mul_eq_mul_div,mul_div_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ((x.atRadius hs).dsum n U) h.le)
    apply max_le
    · refine mul_le_mul_of_nonneg_left ((x.size_radius hs hr n _).trans ?_) h.le
      exact single_le_sum (f := fun a ↦ (x.atRadius hs).size n (axisD x.side a U))
        (fun _ _ ↦ (x.atRadius hs).size_nn _ _) (mem_univ b)
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ ↦
      (x.mark_le _ _ _).trans (x.size_radius hs hr n _)) h.le

end ScalePoint

end CoulombBEC
