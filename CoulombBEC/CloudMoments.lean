module

public import CoulombBEC.SmearDecay
public import CoulombBEC.RelativeSeries

/-!
# Uniform derivative moments of the periodic Coulomb cloud at any radius
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {ℓ R : ℝ}

def cloudEnvelope (n : ℕ) := cloudTail 0 + cloudTail n
def cloudConstant (n : ℕ) := shellConstant * (cloudEnvelope n + cloudEnvelope (n+4))
def cloudSymbol (ℓ R : ℝ) (p : Wave) :=
  green ℓ p * smearSymbol ℓ R p / ℓ^3

theorem cloudEnvelope_pos (n : ℕ) : 0 < cloudEnvelope n :=
  add_pos (cloudTail_pos _) (cloudTail_pos _)

theorem cloudConstant_pos (n : ℕ) : 0 < cloudConstant n :=
  mul_pos shellConstant_pos (add_pos (cloudEnvelope_pos _) (cloudEnvelope_pos _))

theorem cloud_decay (hr : 0 < R) (n : ℕ) (p : Wave) :
    (R*radius ℓ p)^n * |smearSymbol ℓ R p| ≤ cloudEnvelope n := by
  have hn := mul_nonneg hr.le (radius_nonneg ℓ p)
  rcases le_total (R*radius ℓ p) 1 with h|h
  · refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hn h)).trans ?_
    exact le_add_of_le_of_nonneg (by simpa using smearSymbol_decay (ℓ:=ℓ) hr 0 p)
      (cloudTail_pos _).le
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h (show n ≤ 2*n by omega))
    (abs_nonneg _)).trans ((smearSymbol_decay hr n p).trans
      (le_add_of_nonneg_left (cloudTail_pos _).le))

theorem cloud_le_green (hl : 0 < ℓ) (hr : 0 < R) (n : ℕ) (p : Wave) :
    (R*radius ℓ p)^n * |cloudSymbol ℓ R p| ≤
      green ℓ p * (cloudEnvelope n / ℓ^3) := by
  rw [cloudSymbol,abs_div,abs_mul,abs_of_nonneg (green_nonneg _ _),abs_of_pos (pow_pos hl 3)]
  exact (le_of_eq (by ring : _ = green ℓ p * ((R * radius ℓ p)^n *
    |smearSymbol ℓ R p| / ℓ^3))).trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (cloud_decay hr n p) (pow_pos hl _).le) (green_nonneg _ _))

theorem cloud_le_square (hl : 0 < ℓ) (hr : 0 < R) (n : ℕ) (p : Wave)
    (hp : R⁻¹ ^ 2 ≤ energy ℓ p) :
    (R*radius ℓ p)^n * |cloudSymbol ℓ R p| ≤
      green ℓ p ^ 2 * (cloudEnvelope (n+4) / ℓ^3 / R^2) := by
  have hk : 1 ≤ (R*radius ℓ p)^2 := by
    rw [mul_pow]
    rw [inv_pow,← one_div,div_le_iff₀ (sq_pos_of_pos hr),mul_comm] at hp
    exact hp
  have hk' : 0 < radius ℓ p := lt_of_le_of_ne (radius_nonneg ..)
    (by intro he; rw [← he,mul_zero] at hk; norm_num at hk)
  have hh := cloud_le_green hl hr (n+4) p
  have he := (mul_le_mul_of_nonneg_right hk
    (mul_nonneg (pow_nonneg (by positivity : 0 ≤ R*radius ℓ p) n)
      (abs_nonneg (cloudSymbol ℓ R p)))).trans_eq
    (show (R*radius ℓ p)^2*((R*radius ℓ p)^n*|cloudSymbol ℓ R p|) =
      (R*radius ℓ p)^(n+4)*|cloudSymbol ℓ R p| / (R*radius ℓ p)^2 by
        rw [pow_add]; field_simp)
  rw [one_mul] at he
  refine he.trans ((div_le_div_of_nonneg_right hh (sq_nonneg _)).trans_eq ?_)
  rw [green,energy]; field_simp

theorem cloud_partial (hl : 0 < ℓ) (hr : 0 < R) (n : ℕ) (t : Finset Wave) :
    ∑ p ∈ t, radius ℓ p ^ n * |cloudSymbol ℓ R p| ≤ cloudConstant n / R^(n+1) := by
  have lo := coulomb_low hl (inv_pos.mpr hr) (t.filter fun p ↦ energy ℓ p < R⁻¹ ^ 2)
    (fun _ hp ↦ (mem_filter.mp hp).2)
  have hi := green_sq_high hl (inv_pos.mpr hr) (t.filter fun p ↦ R⁻¹ ^ 2 ≤ energy ℓ p)
    (fun _ hp ↦ (mem_filter.mp hp).2)
  have ht := add_le_add (mul_le_mul_of_nonneg_right lo
    (div_nonneg (cloudEnvelope_pos n).le (pow_pos hl 3).le))
    (mul_le_mul_of_nonneg_right hi (div_nonneg
      (div_nonneg (cloudEnvelope_pos (n+4)).le (pow_pos hl 3).le) (sq_nonneg R)))
  apply (mul_le_mul_iff_right₀ (pow_pos hr n)).mp
  refine (le_trans ?_ ht).trans_eq ?_
  · rw [mul_sum,sum_filter,sum_filter,sum_mul,sum_mul,← sum_add_distrib]
    refine sum_le_sum fun p _ ↦ ?_
    rw [← mul_assoc,← mul_pow]
    rcases lt_or_ge (energy ℓ p) (R⁻¹ ^ 2) with hp|hp
    · rw [ite_eq_left hp,ite_eq_right (not_le.mpr hp),zero_mul,add_zero]
      exact cloud_le_green hl hr n p
    rw [ite_eq_right (not_lt.mpr hp),ite_eq_left hp,zero_mul,zero_add]
    exact cloud_le_square hl hr n p hp
  rw [cloudConstant,pow_succ]
  field_simp
  ring

theorem cloud_moment_sum (hl : 0 < ℓ) (hr : 0 < R) (n : ℕ) :
    Summable (fun p ↦ radius ℓ p ^ n * |cloudSymbol ℓ R p|) :=
  summable_of_sum_le (fun p ↦ mul_nonneg (pow_nonneg (radius_nonneg ℓ p) _) (abs_nonneg _))
    (cloud_partial hl hr n)

theorem cloud_moment (hl : 0 < ℓ) (hr : 0 < R) (n : ℕ) :
    ∑' p, radius ℓ p ^ n * |cloudSymbol ℓ R p| ≤ cloudConstant n / R^(n+1) :=
  Real.tsum_le_of_sum_le (fun p ↦ mul_nonneg (pow_nonneg (radius_nonneg ℓ p) _) (abs_nonneg _))
    (cloud_partial hl hr n)

theorem cloud_rapid (hl : 0 < ℓ) (hr : 0 < R) : Rapid ℓ (cloudSymbol ℓ R) := by
  intro n
  apply Summable.of_abs
  simpa only [energy,abs_mul,abs_pow,abs_of_nonneg (radius_nonneg ℓ _),← pow_mul] using
    cloud_moment_sum hl hr (2*n)

end CoulombBEC
