module

public import CoulombBEC.RegularSpectrum

/-!
# High density rate for the inverse-frequency cost, uniform in volume
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {b : Box} {ψ : Amp b.N} {p : Wave} {P : ℝ}

def resolvedConstant := 32 * (20 * hessianConstant + staticConstant + electricCost 2/4)

theorem electricCost_mono {r s : ℝ} (hr : 0 ≤ r) (hs : r ≤ s) :
    electricCost r ≤ electricCost s := by
  have ht := hr.trans hs
  have := fieldConstant_pos
  have := staticConstant_pos
  have := shellConstant_pos
  unfold electricCost potentialCut fieldRate pairConstant
  gcongr

theorem regular_volume (b : Box) (hP : 1 ≤ P) (hd : P^11 ≤ b.density) :
    b.volume * P^7 ≤ b.N / P^4 := by
  have hp := zero_lt_one.trans_le hP
  rw [b.number,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right hd b.vol_pos.le).trans_eq' (by ring)

theorem budget_rate (h : Ground b ψ) (hl : 1 ≤ b.side)
    (hP : 1 ≤ P) (hd : P^11 ≤ b.density) (hu : energy b.side p ≤ P^2) :
    kineticBudget b ψ p ≤ peak b.side p ^ 2 *
      ((20 * hessianConstant + staticConstant) * (b.N:ℝ) / P^4) := by
  have hx := pow_le_pow_right₀ hP (by decide : 7 ≤ (11:ℕ))
  have ht := uniform_hessian h hl hP (hx.trans hd)
  have hk := uniform_kinetic h ((one_le_pow₀ hP).trans hd)
  have hy : energy b.side p * kinetic b.side ψ ≤
      b.N / P^4 * (staticConstant/4) := by
    have := staticConstant_pos
    have := b.vol_pos
    refine (mul_le_mul (hu.trans (pow_le_pow_right₀ hP (by decide : 2 ≤ (7:ℕ)))) hk
      (kinetic_nonneg _ _) (by positivity)).trans ?_
    rw [← mul_assoc,mul_comm _ b.volume]
    exact mul_le_mul_of_nonneg_right (regular_volume b hP hd) (by positivity)
  have hw : 0 ≤ (20 * hessianConstant + staticConstant) * (b.N:ℝ) / P^4 := by
    have := hessianConstant_pos
    have := staticConstant_pos
    positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (show energy b.side p ^ 2 ≤ peak b.side p ^ 2 by rw [peak_sq]; linarith) hw)
  rw [kineticBudget]
  linear_combination 20*(energy b.side p)^2 * ht + 4*(energy b.side p)^2 * hy +
    16*(energy b.side p)^2 * (hessian_bounds h).1

theorem resolved_rate (h : Ground b ψ) (hl : 1 ≤ b.side)
    (hP : 1 ≤ P) (hd : P^11 ≤ b.density) (hu : energy b.side p ≤ P^2) :
    resolvedCost b P p ψ ≤ b.N * energy b.side p * (peak b.side p ^ 2 *
      (resolvedConstant / P^4)) := by
  have he := energy_nonneg b.side p
  have hv := b.vol_pos
  have hx := electricCost_pos (show 0 < (2:ℝ) by norm_num)
  have hp := zero_lt_one.trans_le hP
  have hy : energy b.side p ≤ peak b.side p ^ 2 := by
    rw [peak_sq]
    nlinarith [sq_nonneg (energy b.side p - 1)]
  have hb : b.volume * electricCost P ≤ b.N / P^4 * electricCost 2 := by
    have hc := (electricCost_mono hp.le (show P ≤ 2*P by linarith)).trans
      (electricCost_growth hP)
    refine (mul_le_mul_of_nonneg_left hc hv.le).trans ?_
    rw [mul_comm (electricCost 2),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (regular_volume b hP hd) hx.le
  rw [resolvedCost,resolvedConstant]
  have hf := mul_le_mul hy hb (mul_nonneg hv.le (electricCost_pos hp).le) (sq_nonneg _)
  linear_combination 32*energy b.side p * budget_rate h hl hP hd hu + 8*energy b.side p * hf

end CoulombBEC
