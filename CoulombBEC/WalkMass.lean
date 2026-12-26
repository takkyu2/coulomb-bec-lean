module

public import CoulombBEC.BridgeResidual

/-!
# Uniform comparison with the volume for any pinned transition in range
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {b : Box} {τ B A M : ℝ} {j : PathGrid b τ} {y : j.Vertex} {F : j.Background}

def heatPrice (B τ : ℝ) :=
  2 * heatHeight / (√τ)^3 + 2 * exp (pinPrice B τ) * heatBase * (√τ)^3

theorem heatPrice_pos (B : ℝ) (hτ : 0 < τ) : 0 < heatPrice B τ := by
  have := heatBase_pos
  have := heat_height_pos
  unfold heatPrice
  positivity

theorem PathGrid.Fine.walk_high (h : j.Fine M) (hl : 1 ≤ b.side)
    (hτ : 0 < τ) (ht : τ ≤ 1) (B : ℝ) (y : j.Vertex) :
    j.walk y ≤ exp (heatPrice B τ) * b.volume := by
  have he := (h.1.step _ (Nat.succ_pos _) le_rfl).high y
  rw [Nat.cast_succ,j.duration] at he
  refine (he.trans (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (siteHeat_bound hl hτ ht _)) zero_le_two)).trans ?_
  have hh : 2 * heatHeight / (√τ)^3 ≤ exp (heatPrice B τ) := by
    have hp := heatBase_pos
    exact (le_add_of_nonneg_right (show 0 ≤ 2 * exp (pinPrice B τ) * heatBase * (√τ)^3
      by positivity)).trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hh b.vol_pos.le)
  unfold Box.volume
  ring

theorem PathGrid.Fine.walk_low (h : j.Fine M) (hl : 0 < b.side)
    (hτ : 0 < τ) (hy : siteRadius b.side (meshSite y) ≤ B/128) :
    exp (-heatPrice B τ) * b.volume ≤ j.walk y := by
  have he := (h.1.step _ (Nat.succ_pos _) le_rfl).low y
  rw [Nat.cast_succ,j.duration] at he
  have hp := heatBase_pos
  have hc := heat_height_pos
  rw [exp_neg,inv_mul_eq_div,div_le_iff₀ (exp_pos _),mul_comm]
  have hh : 2 * exp (pinPrice B τ) * heatBase * (√τ)^3 ≤ exp (heatPrice B τ) :=
    (le_add_of_nonneg_left (show 0 ≤ 2 * heatHeight / (√τ)^3 by positivity)).trans
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  refine (pinned_floor hl hτ hy).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right hh (h.walk_pos hτ _).le))
  unfold PathGrid.walk
  linarith only [mul_le_mul_of_nonneg_left he
    (show 0 ≤ exp (pinPrice B τ) * heatBase * (√τ)^3 by positivity)]

def logPrice (B τ A : ℝ) := heatPrice B τ + tiltPrice B τ A

theorem PathGrid.Fine.log_mass (h : j.Fine M) (hl : 1 ≤ b.side) (hτ : 0 < τ)
    (ht : τ ≤ 1) (hu : τ ≤ tubeTime) (hb : 1 ≤ B)
    (hy : siteRadius b.side (meshSite y) ≤ B/128) (hf : j.Budget B F A) :
    |log (j.tubePartition B y F / b.volume)| ≤ logPrice B τ A := by
  have ha := hf.nonneg hτ
  have hp := tubePrice_pos B τ ha
  have hv := b.vol_pos
  have hq := div_pos (h.positive_mass hl hτ ht hu hb hy hf) hv
  rw [abs_le,le_log_iff_exp_le hq,log_le_iff_le_exp hq,le_div_iff₀ hv,div_le_iff₀ hv]
  unfold logPrice tiltPrice
  constructor
  · refine le_trans ?_ (h.partition_low hl hτ ht hu hb hy hf)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (h.walk_low (zero_lt_one.trans_le hl) hτ hy) (exp_pos _).le)
    rw [← mul_assoc,← exp_add]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith only [ha])) hv.le
  · refine (hf.partition_high hτ ht (zero_lt_one.trans_le hb) y).trans ?_
    refine (mul_le_mul_of_nonneg_left (h.walk_high hl hτ ht B y) (exp_pos _).le).trans ?_
    rw [← mul_assoc,← exp_add]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith only [hp])) hv.le

end CoulombBEC
