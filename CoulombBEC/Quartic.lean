module

public import CoulombBEC.Squeezing
public import CoulombBEC.Dyadic

/-!
# Summing the quartic and normal-ordering costs of the canonical state
-/

@[expose] public section
noncomputable section
open Filter Finset

namespace CoulombBEC

variable {ℓ u R : ℝ} {p : Wave} {hℓ : 0 < ℓ} {hu : 0 < u}

theorem polar_anomalous_le (hℓ : 0 < ℓ) (hu : 0 < u) (R : ℝ) (p : Wave) :
    (polar hℓ hu R).anomalous p ≤ 1 / (energy ℓ p * peak ℓ p) := by
  have he := peak_pos ℓ p
  have ht := energy_nonneg ℓ p
  by_cases h : p ∈ (polar hℓ hu R).modes
  · rw [polar_anomalous h]
    apply one_div_le_one_div_of_le (mul_pos (energy_pos hℓ ((polar hℓ hu R).nonzero p h)) he)
    linarith [mul_nonneg ht he.le]
  rw [Band.anomalous_off _ h]
  positivity

theorem polar_total (hℓ : 0 < ℓ) (hu : 0 < u) (R : ℝ) :
    (polar hℓ hu R).total ≤ ℓ ^ 3 * shellConstant := by
  obtain ⟨hs, hw⟩ := lattice_envelope hℓ
  refine (sum_le_sum ?_).trans ((hs.sum_le_tsum _ (fun p _ ↦ envelope_nonneg _)).trans hw)
  intro p hp
  rw [polar_mean hp]
  exact bog_le _

theorem polar_cost (hℓ : 0 < ℓ) (hu : 0 < u) (R : ℝ) :
    (polar hℓ hu R).interactionCost ℓ ≤ ℓ ^ 3 * shellConstant := by
  obtain ⟨hs, hw⟩ := lattice_envelope hℓ
  refine (sum_le_sum ?_).trans ((hs.sum_le_tsum _ (fun p _ ↦ envelope_nonneg _)).trans hw)
  intro p hp
  rw [polar_z hp]
  refine (mul_le_mul_of_nonneg_left (squeeze_le ℓ p) (green_nonneg ℓ p)).trans_eq ?_
  change _ = 1 / (energy ℓ p * peak ℓ p)
  rw [green, one_div, one_div, one_div, mul_inv]

theorem quartic_inner (hp : p ∈ (polar hℓ hu R).modes) (s : Finset Wave) :
    ∑ q ∈ s, green ℓ q * ((polar hℓ hu R).anomalous p * (polar hℓ hu R).anomalous (p+q)) ≤
      8 * ℓ ^ 3 * shellConstant * (1 / (energy ℓ p * peak ℓ p) / radius ℓ p) := by
  have hh := convolution hℓ ((polar hℓ hu R).nonzero p hp) s
  have he := peak_pos ℓ p
  have ht := energy_nonneg ℓ p
  have ha (q : Wave) : green ℓ q * ((polar hℓ hu R).anomalous p *
      (polar hℓ hu R).anomalous (p+q)) ≤ 1 / (energy ℓ p * peak ℓ p) *
        (green ℓ q * green ℓ (p+q)) := by
    rw [mul_left_comm]
    exact mul_le_mul (polar_anomalous_le hℓ hu R p)
      (mul_le_mul_of_nonneg_left
        ((polar_anomalous_le hℓ hu R (p+q)).trans (envelope_green ℓ (p+q))) (green_nonneg ℓ q))
      (mul_nonneg (green_nonneg _ _) (Band.anomalous_nonneg _ _)) (by positivity)
  refine (sum_le_sum fun q _ ↦ ha q).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 1 / (energy ℓ p * peak ℓ p))).trans_eq ?_
  ring

theorem polar_remainder (hℓ : 0 < ℓ) (m : ℕ) (R : ℝ) :
    (polar hℓ (dyadic_pos m) R).remainder ℓ ≤
      8 * (2 * m + 1 : ℝ) * (ℓ ^ 3 * shellConstant) ^ 2 := by
  let B := polar hℓ (dyadic_pos m) R
  refine le_of_tendsto (B.quartic_sum ℓ).hasSum (Eventually.of_forall fun s ↦ ?_)
  simp only [Band.quartic, mul_sum]
  rw [sum_comm]
  refine (sum_le_sum fun p hp ↦ quartic_inner hp s).trans ?_
  rw [← mul_sum]
  have hv := logarithmic hℓ m B.modes (fun _ h ↦ (mem_polar.mp h).1)
  have hs := shellConstant_pos
  refine (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 8 * ℓ ^ 3 * shellConstant)).trans_eq ?_
  ring

end CoulombBEC
