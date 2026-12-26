module

public import CoulombBEC.CoreCharge
public import CoulombBEC.BallKernels

/-!
# A fixed smooth cutoff, rescaled only in the physical radial coordinate
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real Set

def unitCore : ContDiffBump (0:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
def cutProfile (R : ℝ) := stretchProfile R unitCore
def siteCore (ℓ R : ℝ) (z : Site) := radQuot (cutProfile R) (siteRadius ℓ z) / (4*π)
def coreTail (R : ℝ) (k : Space) :=
  radTransform (deriv (deriv (cutProfile R))) k / (4*π)
def centeredCore (ℓ R : ℝ) (z : Site) := siteCore ℓ R z - ∫ t, siteCore ℓ R t

variable {ℓ R r : ℝ}

theorem unitCore_flat : FlatCore unitCore := by
  refine ⟨⟨unitCore.contDiff,unitCore.hasCompactSupport⟩,?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0:ℝ) unitCore.rIn_pos] with t ht
  exact unitCore.one_of_mem_closedBall ht

theorem cut_flat (hr : 0 < R) : FlatCore (cutProfile R) := unitCore_flat.stretch hr

theorem cut_zero (hr : 0 < R) (ht : R ≤ r) : cutProfile R r = 0 := by
  apply unitCore.zero_of_le_dist
  rw [dist_zero_right,norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hr.le) (hr.le.trans ht))]
  change 1 ≤ R⁻¹ * r
  rwa [inv_mul_eq_div,one_le_div hr]

theorem cut_one (hr : 0 < R) (ht : 0 ≤ r) (hu : r ≤ R/2) : cutProfile R r = 1 := by
  apply unitCore.one_of_mem_closedBall
  rw [Metric.mem_closedBall,dist_zero_right,norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hr.le) ht)]
  change R⁻¹ * r ≤ 1/2
  rw [inv_mul_eq_div,div_le_iff₀ hr]
  linarith

theorem siteCore_nn (hl : 0 < ℓ) (R : ℝ) (z : Site) : 0 ≤ siteCore ℓ R z :=
  div_nonneg (div_nonneg unitCore.nonneg (radius_nn hl z)) (by positivity)

theorem siteCore_le (hl : 0 < ℓ) (hr : 0 < R) (z : Site) :
    siteCore ℓ R z ≤ ballKernel ℓ R 1 z / (4*π) := by
  unfold siteCore ballKernel radQuot ballPower
  apply div_le_div_of_nonneg_right _ (by positivity)
  by_cases h : siteRadius ℓ z ∈ Ioc 0 R
  · rw [indicator_of_mem h,pow_one]
    have hp := h.1
    have hb : cutProfile R (siteRadius ℓ z) ≤ 1 := unitCore.le_one
    field_simp
    exact hb
  rw [indicator_of_notMem h]
  have hn := radius_nn hl z
  rcases hn.eq_or_lt with he|he
  · simp only [← he,div_zero,le_refl]
  · have hh : R ≤ siteRadius ℓ z := le_of_not_ge fun h' ↦ h ⟨he,h'⟩
    simp only [cut_zero hr hh,zero_div,le_refl]

theorem siteCore_int (hl : 0 < ℓ) (hr : 0 < R) (hs : R < ℓ/2) :
    Integrable (siteCore ℓ R) volume := by
  have hc := (cut_flat hr).smooth.continuous
  have hm : Measurable (siteCore ℓ R) := by
    unfold siteCore radQuot
    exact ((hc.measurable.comp (siteRadius_cont ℓ).measurable).div
      (siteRadius_cont ℓ).measurable).div_const _
  apply ((ballKernel_int hl hr hs 1).div_const (4*π)).mono_nonneg hm.aestronglyMeasurable
  · exact Eventually.of_forall (siteCore_nn hl R)
  · exact Eventually.of_forall (siteCore_le hl hr)

end CoulombBEC
