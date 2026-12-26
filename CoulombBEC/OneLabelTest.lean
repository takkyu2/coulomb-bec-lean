module

public import CoulombBEC.DirectionSlope
public import CoulombBEC.TimeTilts

/-!
# Combining independent tilts with an additive cost per particle
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real
variable {N : ℕ} {ℓ B C : ℝ} {i : Fin N} {U V : Torus N → ℝ}

structure LabelTest (ℓ : ℝ) (i : Fin N) (U : Torus N → ℝ) (B : ℝ) : Prop where
  smooth : BoxSmooth ℓ U
  other : ∀ a : Axis N, a.1 ≠ i → ∀ X, axisD ℓ a U X = 0
  cost : ∀ X, realDir ℓ U X ≤ B

theorem LabelTest.zero (ℓ : ℝ) (i : Fin N) : LabelTest ℓ i (fun _ ↦ 0) 0 :=
  ⟨BoxSmooth.const _ _,by simp [axisD_const],by simp [realDir,axisD_const]⟩

theorem LabelTest.direction (hl : 0 < ℓ) (i : Fin N) (d : DirectionTest) (c : ℝ) :
    LabelTest ℓ i (fun X ↦ c*directionAt ℓ i d X) (c^2*(4*π)^2) := by
  have h := direction_smooth ℓ i d
  refine ⟨h.scale _,fun a ha X ↦ ?_,fun X ↦ ?_⟩
  · change axisD ℓ a (c • directionAt ℓ i d) X = 0
    rw [h.d_scale hl,Pi.smul_apply,direction_off hl i d (fun he ↦ ha (congrArg Prod.fst he)),
      smul_zero]
  · rw [realDir_scale_sq h hl]
    exact mul_le_mul_of_nonneg_left (direction_dir hl i d X) (sq_nonneg _)

theorem LabelTest.add (h : LabelTest ℓ i U B) (k : LabelTest ℓ i V C)
    (hl : 0 < ℓ) : LabelTest ℓ i (U+V) (2*(B+C)) := by
  refine ⟨h.smooth.add k.smooth,fun a ha X ↦ ?_,fun X ↦ ?_⟩
  · rw [h.smooth.d_add k.smooth hl,Pi.add_apply,h.other a ha X,k.other a ha X,add_zero]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add (h.cost X) (k.cost X)) zero_le_two)
  simp only [realDir,← sum_add_distrib,mul_sum,h.smooth.d_add k.smooth hl,Pi.add_apply]
  exact sum_le_sum fun _ _ ↦ sq_sum_bound _ _

theorem label_collect (hl : 0 < ℓ) {U : Fin N → Torus N → ℝ} {B : Fin N → ℝ}
    (h : ∀ i, LabelTest ℓ i (U i) (B i)) :
    BoxSmooth ℓ (fun X ↦ ∑ i, U i X) ∧
    ∀ X, realDir ℓ (fun Y ↦ ∑ i, U i Y) X ≤ ∑ i, B i := by
  refine ⟨BoxSmooth.finSum fun i _ ↦ (h i).smooth,fun X ↦ ?_⟩
  rw [realDir_independent (fun i ↦ (h i).smooth) hl (fun i ↦ (h i).other)]
  exact sum_le_sum fun i _ ↦ (h i).cost X

end CoulombBEC
