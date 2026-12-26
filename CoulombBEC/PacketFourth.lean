module

public import CoulombBEC.PacketSchur

/-!
# A uniform fourth moment for the recentered Gaussian frame
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

variable {ι : Type*} {ℓ : ℝ}

def packetWeight (ℓ : ℝ) (q : Wave) := (1+energy ℓ q)^2

def packetFourth := (1+6*π^2)^2 * 16 * (16 * (1+shellConstant) * exp (12*π^2))

theorem packetFourth_pos : 0 < packetFourth := by
  have := shellConstant_pos
  unfold packetFourth
  positivity

theorem fourth_heat (ℓ : ℝ) (p : Wave) :
    (1+energy ℓ p)^2 * heat ℓ 1 p ≤ 16 * heat ℓ (1/2) p := by
  have hh := exp_tail (by norm_num : 0 < (1:ℝ)/2) (energy_nonneg ℓ p)
  rw [min_eq_right (by norm_num)] at hh
  have := energy_nonneg ℓ p
  have hx : (1+energy ℓ p)^2 * heat ℓ (1/2) p ≤ 16 := by
    unfold heat
    refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq ?_
    field_simp
    ring
  rw [show heat ℓ 1 p = heat ℓ (1/2) p * heat ℓ (1/2) p by
    unfold heat; rw [← exp_add]; congr 1; ring,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hx (heat_pos _ _ _).le

theorem packet_weight_average (hℓ : 1 ≤ ℓ) (k : Wave) :
    ∃ R : ℝ, HasSum (fun c ↦ packet ℓ 1 k c ^ 2 * packetWeight ℓ (k - recenter c)) R ∧
      R ≤ packetFourth * partitionZ ℓ 1 := by
  have hp := zero_lt_one.trans_le hℓ
  let A := (1+6*π^2)^2 * 16
  have ha : 0 ≤ A := by unfold A; positivity
  have hu : HasSum (fun c ↦ A * heat ℓ (1/2) (c-(k+k))) (A * partitionZ ℓ (1/2)) :=
    ((Equiv.subRight (k+k)).hasSum_iff.mpr (heat_sum hp (by norm_num : 0 < (1:ℝ)/2))).mul_left _
  have he (c) : packet ℓ 1 k c ^ 2 * packetWeight ℓ (k - recenter c) ≤
      A * heat ℓ (1/2) (c-(k+k)) := by
    let p := c - (k+k)
    have hx : 1 + energy ℓ (k - recenter c) ≤ (1+6*π^2)*(1+energy ℓ p) := by
      unfold p
      nlinarith only [recenter_cost hℓ k c,
        mul_nonneg (sq_nonneg π) (energy_nonneg ℓ (c-(k+k)))]
    have ht := energy_nonneg ℓ (k-recenter c)
    rw [packetWeight,packet_sq,mul_comm]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hx _)
      (heat_pos _ _ _).le).trans ?_
    rw [mul_pow,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (fourth_heat ℓ p)
      (sq_nonneg (1+6*π^2))).trans_eq (mul_assoc _ _ _).symm
  have hs := hu.summable.of_nonneg_of_le (fun c ↦
    mul_nonneg (sq_nonneg _) (sq_nonneg _)) he
  refine ⟨_,hs.hasSum,(hs.tsum_le_tsum he hu.summable).trans (hu.tsum_eq.trans_le ?_)⟩
  rw [packetFourth,mul_assoc _ (16 * _ * _)]
  exact mul_le_mul_of_nonneg_left (gaussian_cost hℓ) ha

end CoulombBEC
