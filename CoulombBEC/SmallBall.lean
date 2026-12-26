module

public import CoulombBEC.HighCount
public import CoulombBEC.HeatCharacter

/-!
# The geometric packet detects every particle in a fixed physical ball
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {N : ℕ} {ℓ : ℝ}

def cellRadius := 1/(8*π)
def smallBall (ℓ : ℝ) := shiftBy ℓ '' Metric.closedBall (0:Space) cellRadius

theorem cellRadius_pos : 0 < cellRadius := by unfold cellRadius; positivity

theorem smallBall_closed (ℓ : ℝ) : IsClosed (smallBall ℓ) := by
  have hh : Continuous (shiftBy ℓ) := by
    unfold shiftBy
    apply continuous_pi
    intro i
    fun_prop
  exact ((isCompact_closedBall (0:Space) cellRadius).image hh).isClosed

def ballCount (ℓ : ℝ) (z : Site) (X : Torus N) :=
  ∑ i, (smallBall ℓ).indicator (fun _ ↦ (1:ℝ)) (site X i - z)

theorem ball_count_meas (ℓ : ℝ) (z : Site) : Measurable (ballCount ℓ z (N := N)) :=
  Finset.measurable_fun_sum _ fun i _ ↦
    (measurable_const.indicator (smallBall_closed ℓ).measurableSet).comp
      ((continuous_site i).sub continuous_const).measurable

theorem ball_count_nn (ℓ : ℝ) (z : Site) (X : Torus N) : 0 ≤ ballCount ℓ z X :=
  sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

theorem cell_near (hl : 1 ≤ ℓ) (p : Wave) (hp : p ∈ cellSet ℓ) {z : Site}
    (hz : z ∈ smallBall ℓ) : ‖waveFn (-p) z - 1‖ ≤ 1/2 := by
  obtain ⟨x,hx,rfl⟩ := hz
  rw [Metric.mem_closedBall,dist_zero_right] at hx
  have he : energy ℓ (-p) ≤ cubeEnergy := by
    rw [energy_neg]
    obtain ⟨⟨u,v⟩,_,rfl⟩ := mem_image.mp hp
    exact cube_energy_le hl _ _
  have hh := (shiftBy_chord ℓ x (-p)).trans
    (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx 2) he
      (energy_nonneg _ _) (sq_nonneg _))
  have hq : cellRadius^2 * cubeEnergy ≤ (1/2:ℝ)^2 := by
    unfold cellRadius cubeEnergy
    have := pi_pos
    field_simp
    norm_num
  exact le_of_sq_le_sq (hh.trans hq) (by norm_num)

theorem local_charge_detect (hl : 1 ≤ ℓ) (i : Fin N) (X : Torus N)
    (hz : site X i ∈ smallBall ℓ) : 1/2 ≤ ‖cellAmp ℓ i X‖ := by
  have hc : PacketCentered ℓ (cellSet ℓ) (kick i) (cellLaw ℓ) := (cube_seed hl).balanced i
  have he : cellAmp ℓ i X - 1 =
      ∑ p ∈ cellSet ℓ, (cellLaw ℓ p:ℂ) * (waveFn (-p) (site X i) - 1) := by
    simp only [cellAmp,trigSum,mul_sub,mul_one,sum_sub_distrib,← Complex.ofReal_sum,
      hc.total,Complex.ofReal_one,← kick_neg,character_kick]
  have hh : ‖cellAmp ℓ i X - 1‖ ≤ 1/2 := by
    rw [he]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun p hp ↦ ?_).trans_eq
      (show ∑ p ∈ cellSet ℓ, cellLaw ℓ p * (1/2:ℝ) = 1/2 by
        rw [← sum_mul,hc.total,one_mul]))
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hc.weights p hp)]
    exact mul_le_mul_of_nonneg_left (cell_near hl p hp hz) (hc.weights p hp)
  have hk := norm_sub_norm_le (1:ℂ) (cellAmp ℓ i X)
  rw [norm_one,norm_sub_rev] at hk
  linarith

theorem ball_count_le (hl : 1 ≤ ℓ) (X : Torus N) :
    ballCount ℓ 0 X ≤ 4 * cellCount ℓ X := by
  unfold ballCount cellCount softCount
  rw [mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [sub_zero]
  by_cases hz : site X i ∈ smallBall ℓ
  · rw [Set.indicator_of_mem hz]
    change 1 ≤ 4 * ‖cellAmp ℓ i X‖^2
    nlinarith [local_charge_detect hl i X hz]
  · rw [Set.indicator_of_notMem hz]
    positivity

end CoulombBEC
