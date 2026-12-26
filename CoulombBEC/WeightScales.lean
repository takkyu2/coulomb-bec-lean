module

public import CoulombBEC.WeightProducts
public import CoulombBEC.SmoothJets

/-!
# Changing scalar fields, multiplying by constants, and restricting derivative sums
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {𝕂 : Type} [RCLike 𝕂] {U V : Torus N → 𝕂} {n : ℕ}

namespace ScalePoint

variable (x : ScalePoint N)

theorem weights_scale (hu : BoxSmooth x.side U) (c : 𝕂) (n : ℕ) :
    x.size n (c • U) = ‖c‖ * x.size n U ∧
    ∀ b, x.mark b n (c • U) = ‖c‖ * x.mark b n U := by
  induction n generalizing U with
  | zero => simp [size,mark,norm_mul]
  | succ n ih =>
    have hx (a) := ih (hu.d a)
    simp only [size,mark,hu.d_scale x.hl,fun a ↦ (hx a).1,fun a b ↦ (hx a).2 b,
      Pi.smul_apply,smul_eq_mul,norm_mul,← mul_sum,mul_left_comm x.r ‖c‖,
      mul_max_of_nonneg _ _ (norm_nonneg c),implies_true,and_self]

theorem weights_complex {U : Torus N → ℝ} (hu : BoxSmooth x.side U) (n : ℕ) :
    x.size n (complexifyField U) = x.size n U ∧
      ∀ b, x.mark b n (complexifyField U) = x.mark b n U := by
  have he : ‖complexifyField U x.pos‖ = ‖U x.pos‖ := Complex.norm_real _
  induction n generalizing U with
  | zero => simp [size,mark,he]
  | succ n ih =>
    have hx (a) := ih (hu.d a) (Complex.norm_real _)
    simp only [size,mark,hu.d_cplx x.hl,he,fun a ↦ (hx a).1,fun a b ↦ (hx a).2 b,
      implies_true,and_self]

theorem size_le {m n : ℕ} (h : m ≤ n) (U : Torus N → 𝕂) : x.size m U ≤ x.size n U :=
  monotone_nat_of_le_succ (f := fun k ↦ x.size k U) (fun k ↦ x.size_step k U) h

theorem mark_le_mark (b : Axis N) {m n : ℕ} (h : m ≤ n) (U : Torus N → 𝕂) :
    x.mark b m U ≤ x.mark b n U :=
  monotone_nat_of_le_succ (f := fun k ↦ x.mark b k U) (fun k ↦ x.mark_step b k U) h

theorem dsize (b : Axis N) (n : ℕ) (U : Torus N → 𝕂) :
    x.size n (axisD x.side b U) ≤ x.size (n+1) U / x.r :=
  (le_div_iff₀' x.hr).mpr ((x.mark_first b n U).trans (x.mark_le b _ _))

theorem dsum (n : ℕ) (U : Torus N → 𝕂) :
    ∑ a, x.size n (axisD x.side a U) ≤ x.size (n+1) U / x.r :=
  (le_div_iff₀' x.hr).mpr (x.size_d n U)

theorem dsum_mark (b : Axis N) (n : ℕ) (U : Torus N → 𝕂) :
    ∑ a, x.mark b n (axisD x.side a U) ≤ x.mark b (n+1) U / x.r :=
  (le_div_iff₀' x.hr).mpr (x.mark_d b n U)

end ScalePoint

end CoulombBEC
