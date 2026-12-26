module

public import CoulombBEC.PhysicalLine

/-!
# A regularized inverse-square vector field with a differentiable outer cutoff
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {ε R : ℝ}

def lipRamp (R w : ℝ) := max 0 (1 - w/R^2)

def hardyScale (R ε w : ℝ) := lipRamp R w ^ 2 / (w+ε)

def hardySlope (R ε w : ℝ) :=
  -2 * lipRamp R w / (R^2*(w+ε)) - lipRamp R w ^ 2 / (w+ε)^2

def hardyVector (R ε : ℝ) (x : Space) := hardyScale R ε (‖x‖^2) • x

def hardyPartial (R ε : ℝ) (a : Three) (x : Space) :=
  hardyScale R ε (‖x‖^2) + 2 * (x a)^2 * hardySlope R ε (‖x‖^2)

theorem pos_part_sq_deriv (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ max 0 t ^ 2) (2 * max 0 x) x := by
  rcases lt_trichotomy x 0 with hx|hx|hx
  · rw [max_eq_left hx.le,mul_zero]
    refine (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx] with t ht
    rw [max_eq_left (le_of_lt ht)]
    simp
  · subst x
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have he : Tendsto (fun t : ℝ ↦ max 0 t) (𝓝[≠] 0) (𝓝 0) :=
      by simpa only [max_self] using
        (tendsto_const_nhds (x := (0:ℝ)) |>.max
          (show Tendsto (fun t : ℝ ↦ t) (𝓝[≠] 0) (𝓝 0) from nhdsWithin_le_nhds))
    simp only [max_self,mul_zero,zero_add,zero_pow (by decide : 2 ≠ 0),sub_zero,smul_eq_mul]
    refine he.congr' (Eventually.of_forall fun t ↦ ?_)
    rcases le_or_gt t 0 with h|h
    · simp [max_eq_left h]
    simp only [max_eq_right h.le]
    field_simp
  rw [max_eq_right hx.le]
  have hh : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2*x) x := by
    simpa using! (hasDerivAt_id' x).pow 2
  refine hh.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with t ht
  rw [max_eq_right (le_of_lt ht)]

theorem hardyScale_deriv (hr : 0 < R) (hε : 0 < ε) {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt (hardyScale R ε) (hardySlope R ε w) w := by
  have h := (pos_part_sq_deriv _).comp w
    (((hasDerivAt_id' w).div_const (R^2)).const_sub 1)
  have hp := add_pos_of_nonneg_of_pos hw hε
  convert h.div ((hasDerivAt_id' w).add_const ε) hp.ne' using 1
  · rfl
  simp only [Function.comp_apply,hardySlope,lipRamp]
  field_simp

theorem hardyPartial_deriv (hr : 0 < R) (hε : 0 < ε) (a : Three) (x : Space) :
    HasDerivAt (fun t : ℝ ↦ hardyVector R ε (x + t • axisUnit a) a)
      (hardyPartial R ε a x) 0 := by
  have ht := (((hasDerivAt_id' (0:ℝ)).smul_const (axisUnit a)).const_add x).norm_sq
  simp only [one_smul,zero_smul,add_zero,axis_inner] at ht
  have hh := (HasDerivAt.comp 0 (h := fun t : ℝ ↦ ‖x + t • axisUnit a‖^2)
    (hardyScale_deriv hr hε (sq_nonneg _)) ht).mul (axis_coord a x)
  convert hh using 1
  · rfl
  simp only [Function.comp_apply,hardyPartial,zero_smul,add_zero]
  ring

end CoulombBEC
