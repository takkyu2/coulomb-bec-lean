module

public import CoulombBEC.CrowdedForce

/-!
# A factorized majorant retaining the short volume gain
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ σ : ℝ} {i j k : Fin N} {X : Torus N}
variable {δ : ℝ}

theorem clipped_sum {ι : Type*} {s : Finset ι} {u : ι → ℝ}
    (hn : ∀ i ∈ s, 0 ≤ u i) (hs : 1/2 ≤ 100000000 * ∑ i ∈ s, u i) :
    1 ≤ 200000000 * ∑ i ∈ s, min 1 (u i) := by
  by_cases hh : ∀ i ∈ s, u i ≤ 1
  · rw [sum_congr rfl (fun i hi ↦ min_eq_right (hh i hi))]
    linarith
  push Not at hh
  obtain ⟨i,hi,he⟩ := hh
  have hm := single_le_sum (f := fun i ↦ min 1 (u i)) (fun j hj ↦ le_min zero_le_one (hn j hj)) hi
  rw [min_eq_left he.le] at hm
  linarith

theorem gatedForce_bounds (ℓ δ : ℝ) (i j : Fin N) (X : Torus N) :
    0 ≤ gatedForce ℓ δ i j X ∧ gatedForce ℓ δ i j X ≤ ballKernel ℓ δ 0 (relativeSite i j X) := by
  unfold gatedForce
  split <;> simp [ballKernel_nn]

def crowdCoeff : ℝ := 51200000000

theorem gatedForce_sq (hl : 0 < ℓ) (hd : δ ≤ ℓ/8) (i j : Fin N) (X : Torus N) :
    gatedForce ℓ δ i j X ^ 2 ≤ crowdCoeff * ∑ k ∈ spectators i j,
      ballKernel ℓ δ 0 (relativeSite i j X) * spectatorKernel ℓ δ (relativeSite i k X) := by
  have hn := sum_nonneg (s := spectators i j) fun k _ ↦
    mul_nonneg (ballKernel_nn ℓ δ 0 (relativeSite i j X)) (spectatorKernel_nn ℓ δ (relativeSite i k X))
  unfold gatedForce crowdCoeff
  split_ifs with h
  · by_cases hs : sep ℓ i j X ∈ Set.Ioc 0 δ
    · have hg := hs.1
      have hr := hs.2
      rw [isolation_value hl (hr.trans hd),mul_sum] at h
      have hc := clipped_sum (fun k _ ↦ mul_nonneg (pow_nonneg hg.le 4)
        (show 0 ≤ repel ℓ 0 i k X by unfold repel; positivity)) h
      have he := hc.trans (mul_le_mul_of_nonneg_left
        (sum_le_sum fun k _ ↦ ratio_clipped hl hg hr i k X) (by norm_num))
      rw [← mul_sum,← mul_sum] at he
      rw [← mul_sum,ballKernel,ballPower,← sep,Set.indicator_of_mem hs,pow_zero]
      change (1 / sep ℓ i j X^2)^2 ≤ 51200000000 * (1 / sep ℓ i j X^2 * _)
      field_simp
      linarith
    rw [show ballKernel ℓ δ 0 (relativeSite i j X) = 0 from Set.indicator_of_notMem hs (fun r : ℝ ↦ r^0 / r^2),zero_pow
      (by decide : 2 ≠ 0)]
    simp
  rw [zero_pow (by decide : 2 ≠ 0)]
  exact mul_nonneg (by norm_num) hn

theorem gatedForce_meas (hl : 0 < ℓ) (δ : ℝ) (i j : Fin N) :
    Measurable (gatedForce ℓ δ i j) := by
  have hm (k) : Measurable (repel ℓ 0 i k) :=
    ((safeSq_smooth hl 0 i k).cont hl).measurable.inv.pow_const 2
  have hs : Measurable (surround ℓ 0 i j) :=
    by simpa only [surround,← Finset.sum_apply] using
        (Finset.measurable_sum (spectators i j) (fun k _ ↦ hm k))
  have hf := ((flatSq_smooth hl i j).cont hl).measurable
  have hx : Measurable (isolation ℓ 0 i j) :=
    measurable_const.mul ((hf.mul hf).mul hs)
  have hb : Measurable (ballPower δ 0) :=
    (show Measurable (fun r : ℝ ↦ r^0 / r^2) from
      (measurable_id.pow_const 0).div (measurable_id.pow_const 2)).indicator measurableSet_Ioc
  exact Measurable.ite (measurableSet_le measurable_const hx)
    (hb.comp (pair_radius_cont ℓ i j).measurable) measurable_const

end CoulombBEC
