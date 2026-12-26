module

public import CoulombBEC.Window

/-!
# An explicit polynomial majorant for the finite-box errors
-/

@[expose] public section
noncomputable section
open Real Finset

namespace CoulombBEC

variable {P d : ℝ}

def cutIndex (P : ℝ) := 3 * ⌈P⌉₊

theorem dyadic_cut (hP : 1 ≤ P) : dyadic (cutIndex P) ≤ 1 / P ^ 3 := by
  have hp : 0 < P := by linarith
  have hn (n : ℕ) : (n : ℝ) ≤ 2 ^ n := by
    have h : n+1 ≤ 2 ^ n := Nat.succ_le_of_lt (Nat.lt_two_pow_self)
    exact_mod_cast (show n ≤ 2 ^ n from by omega)
  have h1 := (Nat.le_ceil P).trans (hn _)
  rw [dyadic, cutIndex, one_div, inv_pow, mul_comm (3:ℕ), pow_mul, ← one_div]
  exact one_div_le_one_div_of_le (pow_pos hp _) (pow_le_pow_left₀ hp.le h1 3)

theorem cost_cut (hP : 1 ≤ P) :
    trialCost (cutIndex P) ≤ P * ((2 * shellConstant + 1) / 2 * shellConstant +
      8 * 13 * shellConstant ^ 2) := by
  have hp : 0 < P := by linarith
  have hn : (⌈P⌉₊ : ℝ) < P + 1 := Nat.ceil_lt_add_one hp.le
  have hs := shellConstant_pos
  have ha : 2 * (cutIndex P : ℝ) + 1 ≤ 13 * P := by
    unfold cutIndex
    push_cast
    linarith
  have h1 := mul_le_mul_of_nonneg_right ha (sq_nonneg shellConstant)
  have h2 := le_mul_of_one_le_left (by positivity : 0 ≤
    (2 * shellConstant + 1) / 2 * shellConstant) hP
  unfold trialCost
  linarith only [h1,h2]

theorem energy_rate (hP : 1 ≤ P) (hd : P ^ 4 ≤ d) :
    foldyError d (cutIndex P) ≤ energyConstant / P ^ 3 := by
  have hp : 0 < P := by linarith
  have hd' := (pow_pos hp 4).trans_le hd
  have h1 := mul_le_mul_of_nonneg_left (dyadic_cut hP) shellConstant_pos.le
  have h2 := (div_le_div_of_nonneg_left (trialCost_pos (cutIndex P)).le
    (pow_pos hp _) hd).trans (div_le_div_of_nonneg_right (cost_cut hP) (pow_pos hp _).le)
  refine (add_le_add h1 h2).trans_eq ?_
  unfold energyConstant
  field_simp

theorem scale_hd (hP : 1 ≤ P) (hd : P ^ 4 ≤ d) : 1 ≤ d := (one_le_pow₀ hP).trans hd

theorem static_rate (hP : 1 ≤ P) (hd : P ^ 4 ≤ d) :
    staticCost d (1/P) (foldyError d (cutIndex P)) ≤ staticRate / P := by
  have hp : 0 < P := by linarith
  have h1 : P ^ 3 ≤ d := (pow_le_pow_right₀ hP (by decide : 3 ≤ 4)).trans hd
  have h2 : P ^ 2 ≤ P ^ 3 := pow_le_pow_right₀ hP (by decide)
  have h3 : P ≤ P ^ 2 := by nlinarith
  have he := (energy_rate hP hd).trans
    (div_le_div_of_nonneg_left energyConstant_pos.le (sq_pos_of_pos hp) h2)
  have ha := div_le_div_of_nonneg_left slopeCost_pos.le (sq_pos_of_pos hp) (h2.trans h1)
  have hb := div_le_div_of_nonneg_left (show 0 ≤ 2 * slopeCost from
    mul_nonneg (by norm_num) slopeCost_pos.le) hp (h3.trans (h2.trans h1))
  refine (add_le_add (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (add_le_add (add_le_add he ha) (le_refl ((1/P)^2 * shellConstant)))
      (one_div_pos.mpr hp).le) (by norm_num : (0:ℝ) ≤ 4)) hb).trans_eq ?_
  unfold staticRate
  field_simp

end CoulombBEC
