module

public import CoulombBEC.HeatClosure
public import CoulombBEC.SmoothLower
public import CoulombBEC.TestGap

/-!
# Time intervals chosen before the size and direction of a tilt
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ L t : ℝ} {W U : Torus N → ℝ}

theorem moving_dir_bound (hl : 0 < ℓ) (hw : BoxSmooth ℓ W) (hu : BoxSmooth ℓ U)
    (t A : ℝ) (X : Torus N) :
    realDir ℓ (movingTest U (fun X ↦ -A + W X) t) X ≤
      2 * realDir ℓ U X + 2 * realDir ℓ (movingTest 0 W t) X := by
  have hc : BoxSmooth ℓ (fun _ : Torus N ↦ -A) := BoxSmooth.const _ _
  have hz : BoxSmooth ℓ (0 : Torus N → ℝ) := BoxSmooth.const _ _
  simp only [realDir,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun a _ ↦ ?_
  change axisD ℓ a (U - t • ((fun _ : Torus N ↦ -A) + W)) X ^ 2 ≤ _
  rw [hu.d_sub ((hc.add hw).scale _) hl,(hc.add hw).d_scale hl,hc.d_add hw hl,axisD_const,
    zero_add]
  simp only [movingTest,hz.d_sub (hw.scale _) hl,Pi.sub_apply]
  have hr : axisD ℓ a (0 : Torus N → ℝ) = 0 := axisD_const ℓ a 0
  rw [hr]
  simp only [Pi.zero_apply,zero_sub,neg_sq,hw.d_scale hl]
  nlinarith only [sq_nonneg (axisD ℓ a U X + (t • axisD ℓ a W) X)]

theorem BoxSmooth.dir_interval (hw : BoxSmooth ℓ W) (hl : 0 < ℓ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Icc 0 δ, ∀ X, realDir ℓ (movingTest 0 W t) X < 1/4 := by
  have hz : BoxSmooth ℓ (0 : Torus N → ℝ) := BoxSmooth.const _ _
  refine uniform_short (g:=fun _ ↦ 1/4) (moving_cost hz hw hl) continuous_const (fun X ↦ ?_)
  rw [movingTest,zero_smul,sub_zero]
  change realDir ℓ (fun _ : Torus N ↦ (0:ℝ)) X < _
  norm_num [realDir,axisD_const]

theorem TestFloor.moving_bound (h : TestFloor ℓ L W) (hl : 0 < ℓ) (hw : BoxSmooth ℓ W) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (U : Torus N → ℝ) (B : ℝ), BoxSmooth ℓ U →
      (∀ X, realDir ℓ U X ≤ B) → ∀ t ∈ Set.Icc 0 δ,
        let V := fun X ↦ -(L-1/2-2*B) + W X
        TestFloor ℓ 0 (V - realDir ℓ (movingTest U V t)) := by
  obtain ⟨δ,hδ,hc⟩ := hw.dir_interval hl
  refine ⟨δ,hδ,fun U B hu hb t ht ↦ ?_⟩
  let V := fun X ↦ -(L-1/2-2*B) + W X
  have hv : BoxSmooth ℓ V := (BoxSmooth.const _ _).add hw
  have hh : TestFloor ℓ 0 (fun X ↦ -L + W X) := by
    simpa only [add_neg_cancel] using h.shift hl (-L)
  apply hh.mono_ae hl (cont_int ((hv.cont hl).sub ((moving_smooth hu hv t).real_cont hl)))
  refine ae_of_all _ fun X ↦ ?_
  have hd := moving_dir_bound hl hw hu t (L-1/2-2*B) X
  simp only [V,Pi.sub_apply]
  linarith only [hc t ht X,hd,hb X]

end CoulombBEC
