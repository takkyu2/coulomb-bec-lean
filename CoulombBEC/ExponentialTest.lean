module

public import CoulombBEC.SmoothTransform

/-!
# Exponential moments and tails from a variational gain
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ E : ℝ} {W Y : Torus N → ℝ} {b : Box} {U : Site → ℝ}
    {ψ : Amp b.N} {F : FieldFn b.N} {H : Torus b.N → ℝ}
variable {v : Torus N → ℝ} {V : Torus b.N → ℝ}

theorem BoxSmooth.exp_dir (hv : BoxSmooth ℓ v) (hl : 0 < ℓ) :
    realDir ℓ (Real.exp ∘ v) = fun X ↦ realDir ℓ v X * Real.exp (v X)^2 := by
  funext X
  simp only [realDir,sum_mul]
  refine sum_congr rfl fun a _ ↦ ?_
  have hx : axisD ℓ a (Real.exp ∘ v) X = Real.exp (v X) * axisD ℓ a v X := by
    simpa [axisD,disp_zero] using (hv.slope hl a X).exp.deriv
  rw [hx,mul_pow,mul_comm]

theorem exp_cost (x : ℝ) : Real.exp x ^ 2 ≤ 1 + 2 * (x * Real.exp x ^ 2) := by
  have hi := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(x+x))) (Real.exp_pos (x+x)).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero,Real.exp_add] at hi
  linarith only [hi]

theorem Ground.exp_gain (h : Ground b ψ) (hF : RealWave F ψ)
    (hu : SiteKernel b U (green b.side)) (hc : Continuous H)
    (hw : TestFloor b.side (form b.side ψ) (pairPotential b U - H))
    (hv : BoxSmooth b.side V) {C : ℝ} (hp : 0 < C)
    (hV : ∀ X, realDir b.side V X + C * V X ≤ H X) :
    expect F (fun X ↦ Real.exp (V X)^2) ≤ 1 := by
  have hk := h.form_gain hF hu hc hw (hv.compose Real.contDiff_exp)
  rw [hv.exp_dir b.side_pos] at hk
  have ht := hv.cont b.side_pos
  have hq : Continuous (fun X ↦ Real.exp (V X)^2) := (Real.continuous_exp.comp ht).pow 2
  have hu' : Continuous (fun X ↦ realDir b.side V X * Real.exp (V X)^2) :=
    (hv.real_cont b.side_pos).mul hq
  have hh : Continuous (fun X ↦ V X * Real.exp (V X)^2) := ht.mul hq
  have scale (r : ℝ) : Continuous (fun X ↦ r * (V X * Real.exp (V X)^2)) :=
    continuous_const.mul hh
  have hs := (expect_mono hF.lp (hu'.add (continuous_const.mul hh)) (hc.mul hq)
    (fun X ↦ show realDir b.side V X * Real.exp (V X)^2 +
        C * (V X * Real.exp (V X)^2) ≤ H X * Real.exp (V X)^2 by
      rw [← mul_assoc,← add_mul]
      exact mul_le_mul_of_nonneg_right (hV X) (sq_nonneg _))).trans hk
  change expect F (fun X ↦ realDir b.side V X * Real.exp (V X)^2 +
    C * (V X * Real.exp (V X)^2)) ≤ _ at hs
  rw [expect_add hF.lp hu' (scale C),expect_scale] at hs
  have hz : expect F (fun X ↦ V X * Real.exp (V X)^2) ≤ 0 :=
    nonpos_of_mul_nonpos_right (by linarith only [hs] :
      C * expect F (fun X ↦ V X * Real.exp (V X)^2) ≤ 0) hp
  have he := expect_mono hF.lp hq (continuous_const.add (continuous_const.mul hh))
    (fun X ↦ exp_cost (V X))
  change _ ≤ expect F (fun X ↦ 1 + 2 * (V X * Real.exp (V X)^2)) at he
  rw [expect_add hF.lp continuous_const (scale 2),expect_const,
    expect_scale,hF.mass_eq,h.2.2.1] at he
  linarith only [he,hz]

theorem exp_gain_tail (hf : MemLp F 2 volume) (hc : Continuous V)
    (hm : expect F (fun X ↦ Real.exp (V X)^2) ≤ 1)
    {A : Set (Torus b.N)} (hA : MeasurableSet A) {r : ℝ} (ha : ∀ X ∈ A, r ≤ 2*V X) :
    (∫ X in A, ‖F X‖^2) ≤ Real.exp (-r) := by
  apply (mul_le_mul_iff_right₀ (Real.exp_pos r)).mp
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero,← integral_const_mul,← integral_indicator hA]
  refine le_trans (integral_mono (((normSq_int hf).const_mul _).indicator hA)
    (expect_int hf (show Continuous (fun X ↦ Real.exp (V X)^2) from
      (Real.continuous_exp.comp hc).pow _)) (fun X ↦ ?_)) hm
  by_cases hx : X ∈ A
  · rw [Set.indicator_of_mem hx]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [sq,← Real.exp_add,← two_mul]
    exact Real.exp_le_exp.mpr (ha X hx)
  · rw [Set.indicator_of_notMem hx]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

end CoulombBEC
