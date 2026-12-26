module

public import CoulombBEC.Window

/-!
# Explicit density-dependent choice of both error parameters
-/

@[expose] public section
noncomputable section
open Filter Topology Real Finset

namespace CoulombBEC

def logIndex (d : ℝ) := ⌈log d / log 2⌉₊

variable {d : ℝ}

theorem dyadic_log (hd : 0 < d) : dyadic (logIndex d) ≤ 1 / d := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hh := (div_le_iff₀ h2).mp (Nat.le_ceil (log d / log 2))
  have hb : d ≤ (2 : ℝ) ^ logIndex d := by
    rw [← Real.log_le_log_iff hd (by positivity), Real.log_pow]
    exact hh
  rw [dyadic, one_div, inv_pow, ← one_div]
  exact one_div_le_one_div_of_le hd hb

theorem log_cost (hd : 1 ≤ d) :
    shellConstant + trialCost (logIndex d) ≤ logConstant * (1 + log d) := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hl := Real.log_nonneg hd
  have hh := (Nat.ceil_lt_add_one (div_nonneg hl h2.le)).le
  have he : (2 * logIndex d + 1 : ℝ) ≤ (3 + 2 / log 2) * (1 + log d) := by
    unfold logIndex
    simp only [div_eq_mul_inv] at hh ⊢
    linarith only [hh,hl,inv_pos.mpr h2]
  have hs := shellConstant_pos
  have ha := mul_le_mul_of_nonneg_right he (sq_nonneg shellConstant)
  have hb := mul_nonneg (by positivity : 0 ≤
    shellConstant + (2 * shellConstant + 1) / 2 * shellConstant) hl
  unfold trialCost logConstant
  linarith only [ha,hb]

theorem log_foldy (hd : 1 ≤ d) :
    foldyError d (logIndex d) ≤ logConstant * logWeight d := by
  have hp := zero_lt_one.trans_le hd
  have ht := mul_le_mul_of_nonneg_left (dyadic_log hp) shellConstant_pos.le
  refine (add_le_add ht (le_refl (trialCost (logIndex d) / d))).trans ?_
  rw [← mul_div_assoc, mul_one, ← add_div, logWeight, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (log_cost hd) hp.le

theorem log_weight (hd : 1 ≤ d) : 1 / d ≤ logWeight d ∧ logWeight d ≤ 1 := by
  have hp := zero_lt_one.trans_le hd
  constructor
  · exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (Real.log_nonneg hd)) hp.le
  rw [logWeight, div_le_iff₀ hp]
  linarith [Real.log_le_sub_one_of_pos hp]

theorem average_bound (hd : 1 ≤ d) :
    averageCost d (√(logWeight d)) (foldyError d (logIndex d)) ≤
      responseConstant * √(logWeight d) := by
  obtain ⟨ha,hb⟩ := log_weight hd
  have hw := (one_div_pos.mpr (zero_lt_one.trans_le hd)).trans_le ha
  have hr := Real.sqrt_pos_of_pos hw
  have hs := Real.sq_sqrt hw.le
  have hh : √(logWeight d) ≤ 1 := by nlinarith
  have hd' : 1 / d ≤ √(logWeight d) := ha.trans (by nlinarith)
  have hc : diffCost d (√(logWeight d)) (foldyError d (logIndex d)) ≤
      (logConstant + slopeCost + shellConstant) * √(logWeight d) := by
    rw [diffCost, div_le_iff₀ hr, mul_assoc, ← sq, hs]
    have hm := mul_le_mul_of_nonneg_left ha slopeCost_pos.le
    rw [← mul_div_assoc,mul_one] at hm
    linarith only [hm, log_foldy hd]
  unfold averageCost responseConstant
  have h1 := mul_le_mul_of_nonneg_left hd' (mul_pos (mul_pos (by norm_num : (0:ℝ) < 12)
    staticConstant_pos) shellConstant_pos).le
  rw [← mul_div_assoc, mul_one] at h1
  linarith only [h1,hc]

end CoulombBEC
