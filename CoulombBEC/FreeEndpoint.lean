module

public import CoulombBEC.MatrixDefect

/-!
# Vanishing error of the extra free step at the boundary
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {f : Amp b.N} {F : FieldFn b.N} {E ε : ℝ}

theorem Ground.free_error (h : Ground b f) (hf : RealWave F f) (he : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), waveSize (jointMove b.side s F - F) ≤ ε := by
  obtain ⟨G,hg⟩ := h.eigen.regular.lap.represent
  choose H hk using fun t ↦ heat_exists b.side (shortTime_nn t) hf.lp
  have ht := (heatQuot_strong hk hf hg).waveSize_limit
  have hu : Tendsto (fun t ↦ t * waveSize (heatQuot F H t)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds).mul ht
  filter_upwards [hu.eventually (gt_mem_nhds he),shortTime_eq,self_mem_nhdsWithin]
    with t ht hs hp
  have hp' : 0 < t := hp
  have ha := hk t
  rw [hs] at ha
  have hb := ha.unique (jointMove_pair b.side_pos hp' hf.lp)
  change t * waveSize (fun X ↦ (shortTime t:ℂ)⁻¹ * ((F - H t) X)) < ε at ht
  rw [hs,waveSize_scale,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp',
    mul_inv_cancel_left₀ hp'.ne',waveSize_sub_swap,
    waveSize_congr (hb.sub (EventuallyEq.rfl (f:=F)))] at ht
  exact ht.le

theorem Bottom.plainFloor (h : Bottom b E) (hl : 1 < b.side/2) :
    TestFloor b.side E (pointEnergy b - realDir b.side 0) := by
  have hz : realDir b.side (0 : Torus b.N → ℝ) = 0 := by
    funext X
    change realDir b.side (fun _ : Torus b.N ↦ (0:ℝ)) X = 0
    simp [realDir,axisD_const]
  rw [hz,sub_zero]
  exact h.test_floor (green_kernel zero_lt_one hl)

end CoulombBEC
