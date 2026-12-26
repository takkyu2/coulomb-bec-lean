module

public import CoulombBEC.Cloud

/-!
# Uniform bounds on the momentum profile of the sampling kernel
-/

@[expose] public section
noncomputable section
open Finset Real Filter Topology

namespace CoulombBEC

variable {L : ℝ}

theorem inv_square_tangent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (1/a)^2 - 2*(b-a)/a^3 ≤ (1/b)^2 := by
  field_simp
  nlinarith [mul_nonneg (sq_nonneg (a-b)) (show 0 ≤ a+2*b by positivity)]

theorem profileW_tangent (L : ℝ) (q p : Wave) :
    (2 - 4*energy L p) * profileW L q ≤ profileW L (q+p) + profileW L (q + -p) := by
  have ha := energy_nonneg L q
  have hp := energy_nonneg L p
  have h (v) : 0 < 1 + energy L v := by have := energy_nonneg L v; positivity
  have ht := add_le_add (inv_square_tangent (h q) (h (q+p)))
    (inv_square_tangent (h q) (h (q-p)))
  rw [← sub_eq_add_neg]
  unfold profileW weight
  refine le_trans ?_ ht
  field_simp
  nlinarith [energy_para L q p]

theorem cloudW_slope (hL : 0 < L) (p : Wave) : 1 - cloudW L p ≤ 2 * energy L p := by
  rw [sub_le_comm,cloudW,le_div_iff₀ (gram_pos hL)]
  have hh := (gram_sum hL).mul_left (2 - 4 * energy L p)
  have hu := (overlapW_sum hL p).add (overlapW_sum hL (-p))
  have he := hh.summable.tsum_le_tsum (fun q ↦
    show (2 - 4 * energy L p) * profileW L q ^ 2 ≤
      profileW L q * profileW L (q+p) + profileW L q * profileW L (q + -p) by
        rw [← mul_add,sq,← mul_assoc,mul_comm (2 - _),mul_assoc]
        exact mul_le_mul_of_nonneg_left (profileW_tangent _ _ _) (profileW_pos _ _).le) hu.summable
  rw [hh.tsum_eq,hu.tsum_eq,overlapW_neg] at he
  linarith

theorem samplingCost_pos : 0 < samplingCost := by
  have := shellConstant_pos
  unfold samplingCost
  positivity

theorem gram_lower (hL : 0 < L) : L ^ 3 * exp (-(12*π^2)) ≤ 256 * gramZ L := by
  have hh := (gram_sum hL).mul_left 256
  rw [← hh.tsum_eq]
  refine (partitionZ_lower hL).trans ((heat_sum hL one_pos).summable.tsum_le_tsum ?_ hh.summable)
  intro p
  have hp := energy_nonneg L p
  have ha : 1 + energy L p ≤ 4 * exp (energy L p / 4) := by
    linarith [add_one_le_exp (energy L p / 4)]
  have hb := pow_le_pow_left₀ (by positivity) ha 4
  rw [mul_pow,← exp_nat_mul,show (↑(4:ℕ) : ℝ) * (energy L p / 4) = energy L p by norm_num; ring] at hb
  rw [heat,neg_mul,one_mul,exp_neg,profileW,weight,← pow_mul,show 2*2 = (4:ℕ) by rfl]
  have := exp_pos (energy L p)
  field_simp
  norm_num at hb
  simpa only [mul_comm (256:ℝ)] using hb

theorem profileW_bound (hL : 1 ≤ L) :
    (∑' q, profileW L q)^2 ≤ samplingCost * L^3 * gramZ L := by
  have hl := zero_lt_one.trans_le hL
  have hu : ∑' q, profileW L q ≤ L^3 * (1+shellConstant) := by
    refine (Real.tsum_le_of_sum_le (fun q ↦ (profileW_pos _ q).le) (weight_sq_sum hl)).trans ?_
    linarith [one_le_pow₀ (n := 3) hL]
  have hg := gram_lower hl
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)] at hg
  have h := pow_le_pow_left₀ (tsum_nonneg (fun p ↦ (profileW_pos L p).le)) hu 2
  refine h.trans ?_
  unfold samplingCost
  have hk := mul_le_mul_of_nonneg_left hg
    (show 0 ≤ L^3 * (1+shellConstant)^2 by positivity)
  linarith

end CoulombBEC
