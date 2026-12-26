module

public import CoulombBEC.UniformSlope
public import CoulombBEC.TwistedBounds

/-!
# Short-time thresholds independent of the gradient scale of the tag test
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real
variable {b : Box} {N : ℕ} {ℓ E s B : ℝ} {U : Torus N → ℝ}

theorem free_twist_bound (hl : 0 < ℓ) (hs : 0 < s) (hu : BoxSmooth ℓ U)
    (hB : ∀ X, realDir ℓ U X ≤ B) :
    KernelCap (twistedHeat ℓ s U) (exp (s*B)) := by
  let W : Torus N → ℝ := fun _ ↦ B
  have hw : BoxSmooth ℓ W := BoxSmooth.const _ _
  have hf (t : ℝ) (_ : t ∈ Set.Icc 0 s) :
      TestFloor ℓ 0 (W - realDir ℓ (movingTest U W t)) := by
    refine ⟨cont_int ((hw.cont hl).sub ((moving_smooth hu hw t).real_cont hl)),?_⟩
    intro F _
    rw [zero_mul]
    refine add_nonneg (integral_nonneg fun _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)
      (expect_nonneg F (fun X ↦ sub_nonneg.mpr ?_))
    change realDir ℓ (U - t • (fun _ : Torus N ↦ B)) X ≤ B
    have hh := hB X
    simp only [realDir,hu.d_sub ((BoxSmooth.const ℓ _).scale _) hl,
      (BoxSmooth.const ℓ _).d_scale hl,axisD_const,smul_zero,sub_zero]
    exact hh
  have hc := hu.cont hl
  refine ⟨row_cont fun _ ↦ (twistedHeat_cont hl hs hc).comp (continuous_const.prodMk
    continuous_id),fun F hF ↦ ?_⟩
  rw [twistedHeat_op]
  have hp := jointMove_pair hl hs (weight_lp hc.neg hF)
  have hh := hp.over_interval hu hw hl ⟨hs.le,le_rfl⟩ hf
  rw [weight_cancel] at hh
  have he : ∀ X, U X - movingTest U W s X ≤ s*B := by
    intro X
    simp [movingTest,W]
  exact ⟨weight_lp hc hp.finish,(weight_compare hp.finish hc
    ((moving_smooth hu hw s).cont hl) he).trans
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hh) (exp_pos _).le)⟩

theorem Bottom.uniform_twist (h : Bottom b E) (hl : 1 < b.side/2) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ (U : Torus b.N → ℝ) (B : ℝ), BoxSmooth b.side U →
      (∀ X, realDir b.side U X ≤ B) →
      KernelCap (twistedStep b.side s U (boltzWeight b E s)) (exp (s*(1+2*B))) := by
  have ht : TestFloor b.side E (pointEnergy b - 0) := by
    rw [sub_zero]; exact h.test_floor (green_kernel zero_lt_one hl)
  obtain ⟨W,hw,hp,hg⟩ := ht.smooth_below continuous_zero hl (half_pos zero_lt_one)
  rw [sub_zero] at hg
  obtain ⟨δ,hδ,hh⟩ := hg.moving_bound b.side_pos hw
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds]
    with t ht' hr V A hv ha
  have hc := hv.cont b.side_pos
  refine ⟨twistedStep_row b.side_pos ht' hc _,fun F hF ↦ ?_⟩
  rw [twistedStep_op]
  let c := E-1/2-1/2-2*A
  have hk : BoxSmooth b.side (fun X ↦ -c + W X) := (BoxSmooth.const _ _).add hw
  have hy := jointMove_pair b.side_pos (s:=t) ht' (weight_lp hc.neg hF)
  have hx := hy.over_interval hv hk b.side_pos ⟨le_of_lt ht',hr.le⟩ (hh V A hv ha)
  rw [weight_cancel] at hx
  have hz := (weighted_layer_le hl (le_of_lt ht') E hc (hw.cont b.side_pos) hp hy.finish c).trans
    (mul_le_mul_of_nonneg_left hx (sq_nonneg _))
  rw [show E-c = 1+2*A by unfold c;ring] at hz
  exact ⟨weight_lp hc (point_layer_lp hl (le_of_lt ht') _ hy.finish),
    waveSize_bound (exp_pos _).le hz⟩

end CoulombBEC
