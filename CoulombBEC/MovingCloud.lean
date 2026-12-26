module

public import CoulombBEC.Target
public import CoulombBEC.RandomPlacement

/-!
# Selection of local and transported clouds at fixed total moving intensity
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {J : Type} [Fintype J] {ℓ L : ℝ}
    {M : Torus N → ℝ} {R Q : Torus N → J → ℝ} {x : Axis N} {X : Torus N}

def moveFactor (L : ℝ) := L^2+1

theorem moveFactor_pos (L : ℝ) : 0 < moveFactor L := by unfold moveFactor; positivity

def moveChoice (L : ℝ) (M : Torus N → ℝ) (R Q : Torus N → J → ℝ) :
    Option (J ⊕ J) → Torus N → ℝ
  | none => fun Y ↦ Real.sqrt (1 - moveFactor L * M Y^2)
  | some (.inl y) => fun Y ↦ L * (M Y * R Y y)
  | some (.inr y) => fun Y ↦ M Y * Q Y y

theorem move_choice (hm : BoxSmooth ℓ M) (hr : ∀ y, BoxSmooth ℓ (fun Y ↦ R Y y))
    (hq : ∀ y, BoxSmooth ℓ (fun Y ↦ Q Y y))
    (ha : ∀ Y, moveFactor L * M Y ^ 2 ≤ 1/2)
    (hb : ∀ Y, ∑ y, R Y y^2 = 1) (hc : ∀ Y, ∑ y, Q Y y^2 = 1) :
    SmoothChoice ℓ (moveChoice L M R Q) := by
  constructor
  · rintro (_|(_|_))
    · exact ((BoxSmooth.const ℓ 1).sub ((BoxSmooth.const ℓ (moveFactor L)).mul hm.sq)).sqrt
        (fun Y ↦ show 0 < 1 - moveFactor L*M Y^2 by linarith only [ha Y])
    · exact (BoxSmooth.const ℓ L).mul (hm.mul (hr _))
    · exact hm.mul (hq _)
  · intro Y
    have hp : 0 ≤ 1-moveFactor L*M Y^2 := by linarith only [ha Y]
    simp only [Fintype.sum_option,Fintype.sum_sum_type,moveChoice,Real.sq_sqrt hp,
      mul_pow,← mul_sum,hb,hc]
    unfold moveFactor
    ring

omit [Fintype J] in
theorem stay_choice_cost {d : ℝ} (hm : Varies ℓ x X M d)
    (hp : moveFactor L * M X^2 ≤ 1/2) :
    (axisD ℓ x (moveChoice L M R Q none) X)^2 ≤ moveFactor L*d^2 := by
  have ht : 0 < 1-moveFactor L * M X^2 := by linarith only [hp]
  have hd := ((Varies.fixed 1).minus ((Varies.fixed (moveFactor L)).times hm.squares)).root ht
  rw [moveChoice,hd.value]
  simp only [zero_mul,zero_add,zero_sub,div_pow,neg_sq,mul_pow,Real.sq_sqrt ht.le]
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hp
    (mul_nonneg (moveFactor_pos L).le (sq_nonneg d))]

end CoulombBEC
