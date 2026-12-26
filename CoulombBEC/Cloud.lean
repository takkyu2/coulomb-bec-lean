module

public import CoulombBEC.PacketWidth

/-!
# A squared Fourier series for positive sampling of the empirical measure
-/

@[expose] public section
noncomputable section
open Finset Real Filter Topology

namespace CoulombBEC

variable {L : ℝ}

def gramZ (L : ℝ) := ∑' p, profileW L p ^ 2
def overlapW (L : ℝ) (p : Wave) := ∑' q, profileW L q * profileW L (q+p)
def cloudW (L : ℝ) (p : Wave) := overlapW L p / gramZ L

theorem profileW_pos (L : ℝ) (p : Wave) : 0 < profileW L p := pow_pos (weight_pos _ _) _
theorem profileW_le (L : ℝ) (p : Wave) : profileW L p ≤ 1 :=
  pow_le_one₀ (weight_pos _ _).le (weight_le _ _)
theorem profileW_sum (hL : 0 < L) : Summable (profileW L) :=
  summable_of_sum_le (fun p ↦ (profileW_pos L p).le) (weight_sq_sum hL)
theorem gram_sum (hL : 0 < L) : HasSum (fun p ↦ profileW L p ^ 2) (gramZ L) := by
  apply Summable.hasSum
  refine (profileW_sum hL).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun p ↦ ?_
  rw [sq]
  exact mul_le_of_le_one_right (profileW_pos _ _).le (profileW_le _ _)
theorem gram_pos (hL : 0 < L) : 0 < gramZ L :=
  (gram_sum hL).summable.tsum_pos (fun _ ↦ sq_nonneg _) 0 (pow_pos (profileW_pos _ _) _)

theorem overlapW_sum (hL : 0 < L) (p : Wave) :
    HasSum (fun q ↦ profileW L q * profileW L (q+p)) (overlapW L p) :=
  (product_summable (gram_sum hL).summable (shift_series (gram_sum hL).summable p)).hasSum

theorem profileW_product (L : ℝ) (q p : Wave) :
    profileW L q * profileW L p / 4 ≤ profileW L (q+p) := by
  have hq := energy_nonneg L q
  have hp := energy_nonneg L p
  have hb := energy_nonneg L (q+p)
  have he : 1 + energy L (q+p) ≤ 2 * ((1+energy L q) * (1+energy L p)) := by
    nlinarith [energy_para L q p, energy_nonneg L (q-p)]
  have hi := one_div_le_one_div_of_le (by positivity) he
  rw [show 2 * ((1+energy L q) * (1+energy L p)) =
    (1+energy L q) * (1+energy L p) * 2 by ring, ← one_div_mul_one_div,← one_div_mul_one_div] at hi
  unfold profileW weight
  exact le_trans (le_of_eq (by ring)) (pow_le_pow_left₀ (by positivity) hi 2)

theorem cloudW_lower (hL : 0 < L) (p : Wave) : profileW L p / 4 ≤ cloudW L p := by
  rw [cloudW, le_div_iff₀ (gram_pos hL)]
  have hh := (gram_sum hL).mul_left (profileW L p / 4)
  rw [← hh.tsum_eq,← (overlapW_sum hL p).tsum_eq]
  refine hh.summable.tsum_le_tsum ?_ (overlapW_sum hL p).summable
  intro q
  exact (le_of_eq (by ring : profileW L p / 4 * profileW L q ^ 2 =
    profileW L q * (profileW L q * profileW L p / 4))).trans
      (mul_le_mul_of_nonneg_left (profileW_product L q p) (profileW_pos _ _).le)

theorem cloudW_pos (hL : 0 < L) (p : Wave) : 0 < cloudW L p :=
  (div_pos (profileW_pos _ _) (by norm_num : (0:ℝ)<4)).trans_le (cloudW_lower hL p)

theorem cloudW_zero (hL : 0 < L) : cloudW L 0 = 1 := by
  rw [cloudW,show overlapW L 0 = gramZ L by simp [overlapW,gramZ,sq]]
  exact div_self (gram_pos hL).ne'

theorem overlapW_neg (L : ℝ) (p : Wave) : overlapW L (-p) = overlapW L p := by
  rw [overlapW, ← tsum_shift _ p, overlapW]
  exact tsum_congr fun q ↦ by simp [mul_comm]

theorem cloudW_le (hL : 0 < L) (p : Wave) : cloudW L p ≤ 1 := by
  rw [cloudW, div_le_one (gram_pos hL)]
  have hh := (gram_sum hL).add ((Equiv.addRight p).hasSum_iff.mpr (gram_sum hL))
  simp only [Function.comp_apply,Equiv.coe_addRight] at hh
  have hs := (overlapW_sum hL p).mul_left 2
  have he := hs.summable.tsum_le_tsum (fun q ↦
    show 2 * (profileW L q * profileW L (q+p)) ≤ profileW L q ^2 + profileW L (q+p)^2 by
      nlinarith [sq_nonneg (profileW L q - profileW L (q+p))]) hh.summable
  rw [hs.tsum_eq,hh.tsum_eq] at he
  linarith

def diffs : (Wave × Wave) ≃ (Wave × Wave) where
  toFun pq := (pq.2, pq.2 + pq.1)
  invFun ab := (ab.2 - ab.1, ab.1)
  left_inv pq := by ext <;> simp
  right_inv ab := by ext <;> simp

theorem cloudW_sum (hL : 0 < L) :
    HasSum (cloudW L) ((∑' p, profileW L p)^2 / gramZ L) := by
  have hh := profileW_sum hL
  have hn : 0 ≤ profileW L := fun p ↦ (profileW_pos _ _).le
  have hs := diffs.hasSum_iff.mpr (hh.hasSum.mul hh.hasSum (hh.mul_of_nonneg hh hn hn))
  rw [sq]
  exact (hs.prod_fiberwise (g := overlapW L) (fun p ↦ overlapW_sum hL p)).div_const _

end CoulombBEC
