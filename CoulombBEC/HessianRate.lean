module

public import CoulombBEC.ContactBound
public import CoulombBEC.Bootstrap

/-!
# Subextensive Hessian and fourth moments uniformly over all boxes
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

variable {b : Box} {f : Amp b.N} {R : ℝ}

theorem packetCost_pos : 0 < packetCost := by
  have := shellConstant_pos
  unfold packetCost
  positivity

theorem hessianConstant_pos : 0 < hessianConstant := by
  have := packetCost_pos
  have := samplingCost_pos
  have := staticConstant_pos
  unfold hessianConstant
  positivity

theorem uniform_hessian (h : Ground b f) (hl : 1 ≤ b.side) (hr : 1 ≤ R)
    (hd : R^7 ≤ b.density) :
    hessianCost b f + fourthKinetic b f ≤ hessianConstant * (b.N:ℝ) / R^4 := by
  have hp := zero_lt_one.trans_le hr
  have hq := packetCost_pos
  have hs := staticConstant_pos
  have hv := b.vol_pos
  have hh : 1 ≤ b.density := (one_le_pow₀ hr).trans hd
  have h1 : R^3 * b.volume ≤ (b.N:ℝ)/R^4 := by
    rw [le_div_iff₀ (by positivity : 0 < R^4),b.number]
    exact (show R^3 * b.volume * R^4 = R^7 * b.volume by ring).trans_le
      (mul_le_mul_of_nonneg_right hd hv.le)
  have hk : sampler (R*b.side) 0 ≤ samplingCost * ((b.N:ℝ)/R^4) := by
    refine (sampler_zero (one_le_mul_of_one_le_of_one_le hr hl)).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left h1 samplingCost_pos.le
  have hc : 8*R^2+3*(packetCost+1/2) ≤ (8 + 3*(packetCost+1/2))*R^3 := by
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by decide : 2 ≤ 3))
      (by norm_num)) (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr))
  have ht : (8*R^2 + 3*(packetCost+1/2))*kinetic b.side f ≤
      (8+3*(packetCost+1/2))*(staticConstant/4)*((b.N:ℝ)/R^4) := by
    refine (mul_le_mul hc (uniform_kinetic h hh) (kinetic_nonneg _ _) (by positivity)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1
      (by positivity : 0 ≤ (8 + 3*(packetCost+1/2))*(staticConstant/4)))
    ring
  unfold hessianConstant
  linear_combination hessian_absorb h hl hp + fourth_bound h hl + ht + hk

theorem contact_regular_bound {ε : ℝ} (hf : Regular b.side f) (hl : 1 ≤ b.side)
    (hr : 1 ≤ R) (he : 0 < ε) :
    ((1-2*ε) * (b.N:ℝ)^2 - b.N * (samplingCost * (R*b.side)^3)) * mass f ≤
    contact f + (b.N:ℝ)/ε * (32/R^2 * kinetic b.side f + 8/R^4 * fourthKinetic b f) := by
  refine le_trans ?_ (contact_lower hf (zero_lt_one.trans_le hr) he)
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (sampler_zero (one_le_mul_of_one_le_of_one_le hr hl))
      b.num_pos.le) _) (mass_nonneg _)

theorem contact_deficit (h : Ground b f) (hl : 1 ≤ b.side) (hr : 1 ≤ R)
    (hd : R^7 ≤ b.density) :
    0 ≤ ((b.N:ℝ)*(b.N - 1) - contact f) / (b.N:ℝ)^2 ∧
    ((b.N:ℝ)*(b.N - 1) - contact f) / (b.N:ℝ)^2 ≤ 4 * hessianConstant / R^4 := by
  have hn := b.num_pos
  have he : ((b.N:ℝ)*(b.N - 1) - contact f) / (b.N:ℝ)^2 = 4 * hessianCost b f / b.N := by
    rw [hessian_formula h]
    field_simp
  have hu : 0 ≤ fourthKinetic b f := tsum_nonneg fun _ ↦
    mul_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
  rw [he]
  refine ⟨div_nonneg (mul_nonneg (by norm_num) (hessian_bounds h).1) hn.le,?_⟩
  rw [div_le_iff₀ hn]
  refine (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right hu).trans (uniform_hessian h hl hr hd)) (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
  ring

end CoulombBEC
