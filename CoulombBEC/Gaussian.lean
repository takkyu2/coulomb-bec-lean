module

public import CoulombBEC.Green

/-!
# Exact heat multipliers from packets centered on the doubled momentum grid
-/

@[expose] public section
noncomputable section
open Finset Real Filter Topology

namespace CoulombBEC

variable {ℓ s : ℝ}

def heat (ℓ s : ℝ) (p : Wave) := exp (-s * energy ℓ p)
def partitionZ (ℓ s : ℝ) := ∑' p, heat ℓ s p
def packet (ℓ s : ℝ) (k c : Wave) := heat ℓ (s / 2) (c - (k + k))

theorem heat_pos (ℓ s : ℝ) (p : Wave) : 0 < heat ℓ s p := exp_pos _

@[simp] theorem heat_zero (ℓ s : ℝ) : heat ℓ s 0 = 1 := by simp [heat]
@[simp] theorem heat_neg (ℓ s : ℝ) (k : Wave) : heat ℓ s (-k) = heat ℓ s k := by simp [heat]

theorem exp_tail {u x : ℝ} (hu : 0 < u) (hx : 0 ≤ x) :
    exp (-u*x) ≤ (1 / min 1 (u/2))^2 * (1/(1+x))^2 := by
  have hm : 0 < min 1 (u/2) := by positivity
  have he : min 1 (u/2) * (1+x) ≤ exp (u*x/2) := by
    have ht := mul_le_mul_of_nonneg_right (min_le_right 1 (u/2)) hx
    linarith [min_le_left (1:ℝ) (u/2), add_one_le_exp (u*x/2)]
  rw [neg_mul,exp_neg,← one_div,← mul_pow,one_div_mul_one_div,
    show exp (u*x) = exp (u*x/2)^2 by rw [sq,← exp_add]; congr 1; ring,
    div_pow, one_pow]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) he 2)

theorem heat_sum (hℓ : 0 < ℓ) (hs : 0 < s) :
    HasSum (heat ℓ s) (partitionZ ℓ s) := by
  have hw := summable_of_sum_le (fun k ↦ sq_nonneg _) (weight_sq_sum hℓ)
  exact ((hw.mul_left ((1 / min 1 (s/2))^2)).of_nonneg_of_le
    (fun p ↦ (heat_pos ℓ s p).le) (fun p ↦ exp_tail hs (energy_nonneg ℓ p))).hasSum

theorem partitionZ_pos (hℓ : 0 < ℓ) (hs : 0 < s) : 0 < partitionZ ℓ s :=
  (heat_sum hℓ hs).summable.tsum_pos (fun p ↦ (heat_pos ℓ s p).le) 0 (heat_pos _ _ _)

theorem partitionZ_upper (hℓ : 0 < ℓ) (hs : 0 < s) :
    partitionZ ℓ s ≤ (1 / min 1 (s/2))^2 * (1 + ℓ ^ 3 * shellConstant) := by
  apply Real.tsum_le_of_sum_le (fun p ↦ (heat_pos ℓ s p).le)
  intro t
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (weight_sq_sum hℓ t) (sq_nonneg _))
  rw [mul_sum]
  exact sum_le_sum fun p _ ↦ exp_tail hs (energy_nonneg _ _)

theorem packet_mul (ℓ s : ℝ) (k l c : Wave) :
    packet ℓ s k c * packet ℓ s l c =
    heat ℓ s (l-k) * heat ℓ s (c-(k+l)) := by
  unfold packet heat
  rw [← exp_add,← exp_add]
  congr 1
  have h := energy_para ℓ (c - (k+l)) (l-k)
  rw [show c - (k+l) + (l-k) = c - (k+k) by abel,
    show c - (k+l) - (l-k) = c - (l+l) by abel] at h
  linear_combination -s/2 * h

theorem packet_overlap (hℓ : 0 < ℓ) (hs : 0 < s) (k l : Wave) :
    HasSum (fun c ↦ packet ℓ s k c * packet ℓ s l c)
      (heat ℓ s (l-k) * partitionZ ℓ s) := by
  simp only [packet_mul]
  exact ((Equiv.subRight (k+l)).hasSum_iff.mpr (heat_sum hℓ hs)).mul_left _

theorem packet_mass (hℓ : 0 < ℓ) (hs : 0 < s) (k : Wave) :
    HasSum (fun c ↦ packet ℓ s k c ^ 2) (partitionZ ℓ s) := by
  simpa only [sq,sub_self,heat_zero,one_mul] using packet_overlap hℓ hs k k

end CoulombBEC
