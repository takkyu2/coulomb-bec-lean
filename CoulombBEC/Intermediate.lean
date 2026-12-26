module

public import CoulombBEC.Depletion
public import CoulombBEC.Scales

/-!
# Closing the infrared feedback in intermediate boxes
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {b : Box} {ψ : Amp b.N} {P u : ℝ}

theorem remainder_rate (h : Ground b ψ) (hP : 1 ≤ P) (hd : P ^ 4 ≤ b.density) :
    remainderCost b ψ P (cutIndex P) ≤
      (variationConstant + 2 * shellConstant * depleted b ψ) / P ^ 3 := by
  have hp : 0 < P := by linarith
  have h1 := energy_rate hP hd
  have h2 := div_le_div_of_nonneg_left slopeCost_pos.le (pow_pos hp 3)
    ((pow_le_pow_right₀ hP (by decide : 3 ≤ 4)).trans hd)
  have h3 := mul_le_mul_of_nonneg_right hd
    (mul_nonneg (sub_nonneg.mpr (qZero_bounds b.num_pos h.1 h.2.2.1).2) shellConstant_pos.le)
  have h4 : (1 - qZero ψ) * shellConstant * P ≤
      shellConstant * depleted b ψ / P ^ 3 := by
    rw [le_div_iff₀ (pow_pos hp 3), depleted]
    linarith only [h3]
  unfold remainderCost variationConstant
  simp only [div_eq_mul_inv] at h1 h2 h4 ⊢
  linarith only [h1,h2,h4]

theorem balance_rate (h : Ground b ψ) (hℓ : 1 ≤ b.side) (hP : 1 ≤ P)
    (hd : P ^ 4 ≤ b.density) :
    (∑' p, |balance b ψ p|) ≤
      b.volume * ((variationConstant + 2 * shellConstant * depleted b ψ) / P ^ 3) :=
  (balance_abs h hℓ (scale_hd hP hd) (zero_lt_one.trans_le hP) (cutIndex P)).trans
    (mul_le_mul_of_nonneg_left (remainder_rate h hP hd) b.vol_pos.le)

theorem mesoscopic_bec (h : Ground b ψ) (hs : SmallBox b P) :
    depleted b ψ ≤ numberConstant := by
  rcases hs with ⟨hℓ,hP,hd,hv,hh⟩
  have h1 := total_from_ir h (scale_hd hP hd) (balance_rate h hℓ hP hd)
  have h2 := mul_le_mul_of_nonneg_right hv variationConstant_pos.le
  have h3 := mul_le_mul_of_nonneg_right hh h.depleted_nonneg
  unfold numberConstant
  simp only [div_eq_mul_inv] at h1 h2 h3 ⊢
  linarith only [h1,h2,h3]

theorem mesoscopic_balance (h : Ground b ψ) (hs : SmallBox b P) :
    (∑' p, |balance b ψ p|) ≤ b.volume * (balanceConstant / P ^ 3) := by
  have hm := mesoscopic_bec h hs
  rcases hs with ⟨hℓ,hP,hd,_⟩
  refine (balance_rate h hℓ hP hd).trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (add_le_add le_rfl ?_)
      (pow_pos (zero_lt_one.trans_le hP) _).le) b.vol_pos.le)
  exact mul_le_mul_of_nonneg_left hm (mul_pos (by norm_num) shellConstant_pos).le

theorem static_scale (h : Ground b ψ) (hℓ : 1 ≤ b.side) (hP : 1 ≤ P)
    (hd : P ^ 4 ≤ b.density) :
    (∑' p, |excess b ψ p|) / b.volume ≤ staticRate / P :=
  (uniform_static h hℓ (scale_hd hP hd) (cutIndex P)
    (one_div_pos.mpr (zero_lt_one.trans_le hP)) (one_div_le_one_div_of_le one_pos hP
      |>.trans_eq one_div_one)).trans (static_rate hP hd)

theorem mesoscopic_depletion (h : Ground b ψ) (hs : SmallBox b P) (hu : 0 < u) :
    |depleted b ψ - boxSum b.side| ≤ numberError b.side P u ∧
    ∀ s : Finset Wave, ∑ p ∈ s, (1 + energy b.side p) * |outside ψ p - reference b.side p| ≤
      b.volume * (numberError b.side P u + kineticError P) :=
  depletion_transfer h hu (mesoscopic_balance h hs) (static_scale h hs.1 hs.2.1 hs.2.2.1)

end CoulombBEC
