module

public import CoulombBEC.LinearForce

/-!
# A growing transfer window for each fixed physical wave number, with no relation between density and volume
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

variable {b : Box} {ψ : Amp b.N} {P : ℝ} {p : Wave}

theorem electricCost_pos {P : ℝ} (hP : 0 < P) : 0 < electricCost P := by
  have := fieldRate_pos P
  have := pairConstant_pos P
  have := potentialCut_pos hP
  unfold electricCost
  positivity

theorem electricCost_growth (hP : 1 ≤ P) :
    electricCost (2*P) ≤ electricCost 2 * P^7 := by
  have h₁ : 1 ≤ P^2 := one_le_pow₀ hP
  have h₂ : 1 ≤ P^4 := one_le_pow₀ hP
  have h₃ : 1 ≤ P^6 := one_le_pow₀ hP
  have hp := zero_lt_one.trans_le hP
  have hf := fieldConstant_pos
  have hx := staticConstant_pos
  have hs := shellConstant_pos
  have ha : potentialCut (2*P) ≤ potentialCut 2 * P := by
    unfold potentialCut
    nlinarith
  have hb : pairConstant (2*P) ≤ pairConstant 2 * P^6 := by
    have hh : (1+4*(2*P)^2)^2 ≤ (1+4*(2:ℝ)^2)^2 * P^6 := by
      have hj := pow_le_pow_right₀ hP (by decide : 4 ≤ (6:ℕ))
      nlinarith
    unfold pairConstant
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 16))
      hf.le).trans_eq (by ring)
  have hc : fieldRate (2*P) ≤ fieldRate 2 * P^2 := by
    unfold fieldRate
    nlinarith
  have he : (1+(2*P)^2)^2 ≤ (1+(2:ℝ)^2)^2 * P^4 := by
    nlinarith [pow_le_pow_right₀ hP (by decide : 2 ≤ (4:ℕ))]
  have hm : 16 * fieldRate (2*P) * (1+(2*P)^2)^2 ≤
      16 * fieldRate 2 * (1+(2:ℝ)^2)^2 * P^6 := by
    have := fieldRate_pos 2
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 16))
      he (sq_nonneg _) (by positivity)).trans_eq (by ring)
  rw [electricCost,electricCost]
  have := fieldRate_pos 2
  have := pairConstant_pos 2
  refine (mul_le_mul (add_le_add hb hm) ha (potentialCut_pos (by positivity)).le
    (by positivity)).trans_eq ?_
  ring

theorem forceError_rate (b : Box) (hP : 1 ≤ P) (hd : P^11 ≤ b.density) (p : Wave) :
    forceError b.density P (energy b.side p) ≤
      (2 * energy b.side p ^ 2 + 780 * energy b.side p * electricCost 2) / P^4 := by
  have hp := zero_lt_one.trans_le hP
  have he := energy_nonneg b.side p
  have hr := electricCost_pos (by positivity : 0 < (2:ℝ)*P)
  rw [forceError,add_div]
  refine add_le_add (le_of_eq (by ring)) ?_
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hd).trans ?_
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (electricCost_growth hP)
    (by positivity : 0 ≤ 780 * energy b.side p)) (pow_pos hp 11).le).trans_eq (by field_simp)

end CoulombBEC
