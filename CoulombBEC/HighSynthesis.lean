module

public import CoulombBEC.HeatRestriction
public import CoulombBEC.SuperpositionLimit

/-!
# A synthesis inequality with a frequency cutoff and no loss in volume
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

variable {b : Box} {P E : ℝ}

theorem broad_diagonal (b : Box) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density) (hP : 1 ≤ P) :
    (∑' p, shortHeat (P*b.side) 1 p) ≤ 4 * b.N * P^2 * (P^2*(1+shellConstant)) := by
  have hp := zero_lt_one.trans_le hP
  have hn : b.volume ≤ b.N := by
    rw [b.number]
    exact le_mul_of_one_le_left b.vol_pos.le hd
  have hh : 1 ≤ (b.N:ℝ) := (b.one_le_volume hl).trans hn
  have hu := pow_le_pow_right₀ hP (by decide : 3 ≤ (4:ℕ))
  have hv := mul_le_mul hu hn b.vol_pos.le (by positivity)
  have ht := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP (n:=4)) hh
  refine (short_upper (mul_pos hp b.side_pos)).trans ?_
  rw [mul_pow]
  unfold Box.volume at hv
  have := shellConstant_pos
  linear_combination 4*ht + 4 * shellConstant * hv

theorem Bottom.broad_core (h : Bottom b E) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density) (hP : 1 ≤ P)
    {s : Finset (Config b.N)} {v : Fin b.N → Amp b.N} (hv : ∀ i, OnCore s (v i))
    (t : Finset Wave) :
    (∑ p ∈ t, profileW (P*b.side) p * mass (synth v p)) ≤ 16 * b.N * P^2 *
      ∑ i, (shiftForm b.side E (v i) (v i) + (P^2 * fieldConstant) * mass (v i)) := by
  have hq := mul_pos (zero_lt_one.trans_le hP) b.side_pos
  obtain ⟨C,hc,hu⟩ := synth_core hv hq
  have hs := (hc.summable.sum_le_tsum t fun p _ ↦ mul_nonneg
    ((div_nonneg (profileW_pos _ _).le (by norm_num : (0:ℝ) ≤ 4)).trans
      (shortHeat_comp hq p).1) (mass_nonneg _)).trans_eq hc.tsum_eq
  calc
    _ ≤ 4 * C := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 4))
      rw [mul_sum]
      refine sum_le_sum fun p _ ↦ ?_
      rw [← mul_assoc,mul_comm (4:ℝ)]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by norm_num : (0:ℝ) < 4)).mp
        (shortHeat_comp hq p).1) (mass_nonneg _)
    _ ≤ _ := by
      have hi (i : Fin b.N) := (shorter_charge b.side_pos hP s i (v i)).trans
        (mul_le_mul_of_nonneg_left (h.integralCharge_core hl (hv i) i) (sq_nonneg _))
      refine le_trans (mul_le_mul_of_nonneg_left (hu.trans (add_le_add
        (sum_le_sum (fun i _ ↦ hi i))
        (mul_le_mul_of_nonneg_right (broad_diagonal b hl hd hP)
          (sum_nonneg fun i _ ↦ mass_nonneg _)))) (by norm_num : (0:ℝ) ≤ 4)) ?_
      rw [mul_sum,← sum_add_distrib,mul_sum,mul_sum]
      refine sum_le_sum fun i _ ↦ ?_
      have := shellConstant_pos
      have ht : 0 ≤ (packetCost+1/2) := by unfold packetCost; positivity
      have hh := mul_le_mul_of_nonneg_right (one_le_pow₀ hP (n:=2))
        (mul_nonneg ht (mass_nonneg (v i)))
      have hn := b.num_pos
      unfold fieldConstant
      linear_combination 16 * (b.N:ℝ) * P^2 * hh

end CoulombBEC
