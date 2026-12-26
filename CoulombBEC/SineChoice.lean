module

public import CoulombBEC.TestGap
public import CoulombBEC.WeightComposition

/-!
# Localized tests via a trigonometric partition of unity
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ E : ℝ} {W Y : Torus N → ℝ} {b : Box} {U : Site → ℝ}
    {ψ : Amp b.N} {F : FieldFn b.N} {H : Torus b.N → ℝ}
variable {v : Torus N → ℝ} {V : Torus b.N → ℝ}

def sineChoice (v : Torus N → ℝ) (r : Bool) : Torus N → ℝ :=
  if r then Real.sin ∘ v else Real.cos ∘ v

theorem BoxSmooth.sine_choice (hv : BoxSmooth ℓ v) : SmoothChoice ℓ (sineChoice v) := by
  constructor
  · rintro (_|_)
    · exact hv.compose Real.contDiff_cos
    · exact hv.compose Real.contDiff_sin
  · intro X
    simp [sineChoice]

theorem BoxSmooth.sine_price (hv : BoxSmooth ℓ v) (hl : 0 < ℓ) (X : Torus N) :
    selectionCost ℓ (sineChoice v) X = realDir ℓ v X := by
  rw [selectionCost,Fintype.sum_bool,realDir,realDir,← sum_add_distrib,realDir]
  refine sum_congr rfl fun a _ ↦ ?_
  have hs : axisD ℓ a (sineChoice v true) X = Real.cos (v X) * axisD ℓ a v X := by
    simpa [axisD,sineChoice,disp_zero] using (hv.slope hl a X).sin.deriv
  have hc : axisD ℓ a (sineChoice v false) X = -Real.sin (v X) * axisD ℓ a v X := by
    simpa [axisD,sineChoice,disp_zero] using (hv.slope hl a X).cos.deriv
  rw [hs,hc,mul_pow,mul_pow,neg_sq,← add_mul,Real.cos_sq_add_sin_sq,one_mul]

theorem TestFloor.sin_gain (h : TestFloor ℓ E W) (hk : TestFloor ℓ E (W-Y))
    (hv : BoxSmooth ℓ v) (hl : 0 < ℓ) :
    TestFloor ℓ E (W - fun X ↦ Y X * Real.sin (v X)^2 - realDir ℓ v X) := by
  let B : Bool → Torus N → ℝ := fun r ↦ if r then W-Y else W
  have hb : ∀ r, TestFloor ℓ E (B r) := by rintro (_|_); exact h; exact hk
  have he : (fun X ↦ selectionCost ℓ (sineChoice v) X + blend (sineChoice v) B X) =
      W - fun X ↦ Y X * Real.sin (v X)^2 - realDir ℓ v X := by
    funext X
    rw [hv.sine_price hl]
    simp [blend,sineChoice,B]
    linear_combination W X * Real.sin_sq_add_cos_sq (v X)
  rw [← he]
  exact hv.sine_choice.mix hl hb

theorem Ground.sine_gain (h : Ground b ψ) (hF : RealWave F ψ)
    (hu : SiteKernel b U (green b.side)) (hc : Continuous H)
    (hw : TestFloor b.side (form b.side ψ) (pairPotential b U - H))
    (hv : BoxSmooth b.side V) :
    expect F (fun X ↦ H X * Real.sin (V X)^2) ≤ expect F (realDir b.side V) := by
  have hk := (h.bottom.test_floor hu).sin_gain hw hv b.side_pos
  have ha : Continuous (fun X ↦ H X * Real.sin (V X)^2) :=
    hc.mul ((Real.continuous_sin.comp (hv.cont b.side_pos)).pow _)
  have hb := hv.real_cont b.side_pos
  have hh := h.test_gap hF hu (ha.sub hb) hk
  rw [← sub_nonpos]
  rw [← expect_sub hF.lp ha hb]
  exact hh

end CoulombBEC
