module

public import CoulombBEC.TwistedKernel

/-!
# Weighted operator norm bounds with and without the potential factor
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real
variable {N : ℕ} {b : Box} {L ℓ E ε s : ℝ} {U : Torus b.N → ℝ} {V : Torus N → ℝ}

theorem TestFloor.kernel (h : TestFloor b.side L (pointEnergy b - realDir b.side U))
    (hu : BoxSmooth b.side U) (hl : 1 < b.side/2) (E : ℝ) (he : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), KernelCap (twistedStep b.side s U (boltzWeight b E s))
      (exp (s*(E-L+ε))) := by
  obtain ⟨δ,hδ,hh⟩ := h.point_step hu hl he
  have hc := hu.cont b.side_pos
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds]
    with t ht hn
  refine ⟨twistedStep_row b.side_pos ht hc _,fun F hf ↦ ?_⟩
  rw [twistedStep_op]
  have hp := jointMove_pair b.side_pos (s:=t) ht (weight_lp hc.neg hf)
  have hx := hh t ⟨le_of_lt ht,hn.le⟩ hp E
  rw [weight_cancel] at hx
  exact ⟨weight_lp hc (point_layer_lp hl (le_of_lt ht) E hp.finish),
    waveSize_bound (exp_pos _).le hx⟩

theorem BoxSmooth.fixed_heat (hv : BoxSmooth ℓ V) (hl : 0 < ℓ) (he : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), KernelCap (twistedHeat ℓ s V) (exp ε) := by
  have hr := hv.real_cont hl
  obtain ⟨M,hM⟩ := isCompact_univ.bddAbove_image hr.continuousOn
  let W : Torus N → ℝ := fun _ ↦ M+1
  have hw : BoxSmooth ℓ W := BoxSmooth.const _ _
  have hf : TestFloor ℓ 1 (W - realDir ℓ V) := by
    have hcl := (hw.cont hl).sub hr
    refine ⟨cont_int hcl,fun F hg ↦ ?_⟩
    have hn : 0 ≤ ∫ X, dirDensity ℓ F X :=
      integral_nonneg fun X ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [← expect_const]
    refine (expect_mono (hg.form_domain hl).1 continuous_const hcl (fun X ↦ ?_)).trans
      (le_add_of_nonneg_left hn)
    have hh : realDir ℓ V X ≤ M := hM (Set.mem_image_of_mem _ (Set.mem_univ X))
    change 1 ≤ M + 1 - realDir ℓ V X
    linarith
  obtain ⟨δ,hδ,hh⟩ := hf.heat_bound zero_lt_one hv hw hl
  have ht' : ∀ᶠ t in 𝓝[>] (0:ℝ), t*(M+1) < ε :=
    eventually_nhdsWithin_of_eventually_nhds
      ((continuous_id.mul continuous_const).continuousAt.eventually
        (gt_mem_nhds (show (0:ℝ)*(M+1) < ε by simpa)))
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds,
    ht'] with t ht hn hc
  have hu := hv.cont hl
  refine ⟨row_cont (fun X ↦ (twistedHeat_cont hl ht hu).comp
    (continuous_const.prodMk continuous_id)),fun F hF ↦ ?_⟩
  rw [twistedHeat_op]
  have hp := jointMove_pair hl (s:=t) ht (weight_lp hu.neg hF)
  have hx := hh t ⟨le_of_lt ht,hn.le⟩ hp
  rw [weight_cancel] at hx
  have hy : waveSize (weightedWave (movingTest V W t) (jointMove ℓ t (weightedWave (-V) F))) ≤
      waveSize F := sqrt_le_sqrt hx
  have hm := (moving_smooth hv hw t).cont hl
  have hd : ∀ X, V X - movingTest V W t X ≤ ε := by
    intro X
    simp only [movingTest,Pi.sub_apply,sub_sub_cancel,Pi.smul_apply,smul_eq_mul]
    exact hc.le
  exact ⟨weight_lp hu hp.finish,(weight_compare hp.finish hu hm hd).trans
    (mul_le_mul_of_nonneg_left hy (exp_pos _).le)⟩

end CoulombBEC
