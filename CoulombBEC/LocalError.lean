module

public import CoulombBEC.HeatRemainder

/-!
# The finite-density estimate for one-body correlations at bounded displacement
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

variable {M L : ℝ} {b : Box} {ψ : Amp b.N} {r : Site}

def coherenceLoss (a : Wave → ℝ) (r : Site) :=
  ∑' p, (1 - waveCos r p) * a p

theorem loss_series {a : Wave → ℝ} (ha : Summable a) (r : Site) :
    HasSum (fun p ↦ (1-waveCos r p) * a p) (coherenceLoss a r) := by
  refine Summable.hasSum ((ha.sub (ha.abs.of_norm_bounded (phase_dom a r))).congr fun p ↦ ?_)
  rw [sub_mul,one_mul]

def coherenceDifference (b : Box) (ψ : Amp b.N) (r : Site) :=
  (coherenceLoss (occupation ψ) r - coherenceLoss (reference b.side) r) / b.volume

theorem Ground.coherence_sum (h : Ground b ψ) (r : Site) :
    HasSum (fun p ↦ (1-waveCos r p) * particleDifference b ψ p)
      (coherenceDifference b ψ r) := by
  refine (((loss_series h.1.occupation_number.summable r).sub
    (loss_series (reference_hasSum b.side_pos).summable r)).div_const b.volume).congr_fun
      fun p ↦ ?_
  rw [particleDifference,← mul_sub,mul_div_assoc]

theorem Ground.coherence_integral (h : Ground b ψ) (r : Site) (hM : 0 ≤ M) :
    HasSum (fun p ↦ (1-waveCos r p) * Real.exp (-M * energy b.side p) * particleDifference b ψ p)
      (coherenceDifference b ψ r - (integrateHeat b.side (kineticVariation b ψ) 0 M -
        integrateHeat b.side (kineticVariation b ψ) r M)) := by
  have ht (z : Site) := integrated_heat_sum b.side (particleDifference b ψ)
    ((particle_mul b ψ).symm ▸ h.summable_variation) z hM
  simp only [particle_mul] at ht
  refine ((h.coherence_sum r).sub ((ht 0).sub (ht r))).congr_fun fun p ↦ ?_
  rw [show waveCos 0 p = 1 by simp [waveCos]]
  ring

theorem Ground.local_error (h : Ground b ψ) (hM : 0 < M) (hL : 0 ≤ L)
    (hr : ChordBound b.side r L) :
    |coherenceDifference b ψ r - (integrateHeat b.side (kineticVariation b ψ) 0 M -
      integrateHeat b.side (kineticVariation b ψ) r M)| ≤
    L * (heatSeries b.side (kineticVariation b ψ) 0 M + 2/M * (972 * depletionConstant)) := by
  have hs := h.coherence_integral r hM.le
  have ha := (h.summable_variation.abs.of_norm_bounded
    (fun p ↦ heat_dom b.side (kineticVariation b ψ) 0 p hM.le)).hasSum
  have hb := (reference_hasSum b.side_pos).div_const b.volume
  rw [show b.side^3 = b.volume from rfl,mul_div_cancel_left₀ _ b.vol_pos.ne'] at hb
  have hx := hasSum_le (heat_rem_point b ψ hM hL hr) hs.summable.abs.hasSum
    ((ha.add (hb.mul_left (2/M))).mul_left L)
  rw [← hs.tsum_eq]
  exact ((abs_tsum hs.summable).trans hx).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (boxSum_bound b.side_pos).2
      (by positivity))) hL)

end CoulombBEC
