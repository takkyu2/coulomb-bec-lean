module

public import CoulombBEC.HardyDrift
public import CoulombBEC.BallKernels

/-!
# Local estimates with the singularity retained as a monotone limit
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {ε R r : ℝ}

def regularWeight (R ε r : ℝ) :=
  (Set.Ioc 0 R).indicator (fun s ↦ (s^2+ε)⁻¹) r

def innerCount (R r : ℝ) := (Set.Ioc 0 R).indicator (fun _ ↦ (1:ℝ)) r

theorem lipRamp_range (R r : ℝ) : lipRamp R (r^2) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one
    (sub_le_self _ (div_nonneg (sq_nonneg _) (sq_nonneg _)))⟩

theorem hardy_inner (hr : 0 < R) (hε : 0 < ε) (r : ℝ) :
    (r^2+ε)⁻¹ ≤
      3*hardyScale R ε (r^2) + 2*r^2*hardySlope R ε (r^2) + 6/R^2 := by
  let c := lipRamp R (r^2)
  have hc : 0 ≤ c := (lipRamp_range R r).1
  have hd : c ≤ 1 := (lipRamp_range R r).2
  have ha : (1-c) ≤ r^2/R^2 := sub_le_comm.mp (le_max_right _ _)
  have hb : 1-c^2 ≤ 2*(r^2/R^2) := by nlinarith [sq_nonneg (1-c)]
  have h1 : (1-c^2) * R^2 ≤ 2*r^2 := by
    rw [← le_div_iff₀ (sq_pos_of_pos hr)]
    simpa only [mul_div_assoc] using hb
  have ht : 0 < r^2+ε := by positivity
  have h2 : (r^2+ε)⁻¹ ≤ c^2/(r^2+ε) + 2/R^2 := by
    field_simp
    nlinarith
  have h3 : 4/(R^2) * (r^2*c/(r^2+ε)) ≤ 4/R^2 := by
    refine mul_le_of_le_one_right (by positivity) ((div_le_one ht).mpr ?_)
    exact (mul_le_of_le_one_right (sq_nonneg _) hd).trans (le_add_of_nonneg_right hε.le)
  have h4 : 0 ≤ 2*ε*c^2/(r^2+ε)^2 := by positivity
  have he : 3*hardyScale R ε (r^2) + 2*r^2*hardySlope R ε (r^2) =
      c^2/(r^2+ε) + 2*ε*c^2/(r^2+ε)^2 - 4/R^2 * (r^2*c/(r^2+ε)) := by
    unfold hardyScale hardySlope c
    field_simp
    ring
  rw [he]
  linarith only [h2,h3,h4,show 6/R^2 = 2/R^2+4/R^2 by ring]

theorem hardy_lower (hr : 0 < R) (hε : 0 < ε) (x : Space) :
    regularWeight R ε ‖x‖ ≤ ∑ a, hardyPartial R ε a x + 6/R^2 * innerCount R ‖x‖ := by
  by_cases hx : ‖x‖ ∈ Set.Ioc 0 R
  · simp only [hardy_sum,regularWeight,innerCount,Set.indicator_of_mem hx,mul_one]
    exact hardy_inner hr hε _
  simp only [regularWeight,innerCount,Set.indicator_of_notMem hx,mul_zero,add_zero]
  by_cases hz : x = 0
  · subst x
    rw [hardy_sum]
    simp only [norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,add_zero,
      hardyScale,zero_add]
    positivity
  have hh : R ≤ ‖x‖ := le_of_not_gt fun h ↦ hx ⟨norm_pos_iff.mpr hz,h.le⟩
  simp only [hardyPartial_zero hr ε _ hh,sum_const_zero,le_refl]

end CoulombBEC
