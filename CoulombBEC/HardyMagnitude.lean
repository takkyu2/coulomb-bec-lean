module

public import CoulombBEC.HardyDivergence

/-!
# Pointwise size bounds for the vector field and its support
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {ε R r : ℝ}

theorem regularWeight_nn (R : ℝ) (hε : 0 < ε) (r : ℝ) :
    0 ≤ regularWeight R ε r :=
  Set.indicator_nonneg (s := Set.Ioc 0 R) (fun _ _ ↦ inv_nonneg.mpr (by positivity)) _

theorem count_power (R : ℝ) (r : ℝ) :
    0 ≤ innerCount R r ∧ innerCount R r ^ 2 = innerCount R r ∧
      innerCount R r ≤ R * ballPower R 1 r := by
  by_cases h : r ∈ Set.Ioc 0 R
  · simp only [innerCount,ballPower,Set.indicator_of_mem h,pow_one,one_pow,zero_le_one,true_and]
    have hp := h.1
    field_simp
    exact h.2
  simp [innerCount,ballPower,h]

theorem hardy_vector_sq (hr : 0 < R) (hε : 0 < ε) (x : Space) :
    ‖hardyVector R ε x‖^2 ≤ regularWeight R ε ‖x‖ := by
  by_cases h : ‖x‖ ∈ Set.Ioc 0 R
  · have hc := lipRamp_range R ‖x‖
    have ht : lipRamp R (‖x‖^2)^4 ≤ 1 := pow_le_one₀ hc.1 hc.2
    rw [hardyVector,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,hardyScale,regularWeight,
      Set.indicator_of_mem h]
    field_simp
    simpa only [show 2 * 2 = (4:ℕ) from rfl,← pow_mul] using
      (mul_le_of_le_one_right (sq_nonneg ‖x‖) ht).trans (le_add_of_nonneg_right hε.le)
  rw [regularWeight,Set.indicator_of_notMem h]
  by_cases hz : x = 0
  · simp [hz,hardyVector]
  have hh : R ≤ ‖x‖ := le_of_not_gt fun ht ↦ h ⟨norm_pos_iff.mpr hz,ht.le⟩
  simp [hardyVector_zero hr ε hh]

theorem hardy_vector_le (hr : 0 < R) (hε : 0 < ε) (x : Space) :
    ‖hardyVector R ε x‖ ≤ ballPower R 1 ‖x‖ := by
  have hn : 0 ≤ ballPower R 1 ‖x‖ :=
    Set.indicator_nonneg (s := Set.Ioc 0 R) (fun t ht ↦
      div_nonneg (pow_nonneg ht.1.le _) (sq_nonneg _)) _
  apply (sq_le_sq₀ (norm_nonneg _) hn).mp
  refine (hardy_vector_sq hr hε x).trans ?_
  by_cases h : ‖x‖ ∈ Set.Ioc 0 R
  · have hp := h.1
    rw [regularWeight,ballPower,Set.indicator_of_mem h,Set.indicator_of_mem h,pow_one]
    field_simp
    linarith
  simp [regularWeight,ballPower,h]

end CoulombBEC
