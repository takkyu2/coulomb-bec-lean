module

public import CoulombBEC.DyadicInterval

/-!
# A geometric slope pays a linear penalty at every dyadic level
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {L s : ℝ}

def tripSlope (L : ℝ) (j : ℕ) := 2560 * L * (7/5:ℝ)^j

def tripCost (L : ℝ) := 4 * (4 + (2560 * L)^2) * (4 * π)^2

theorem tripCost_pos (L : ℝ) : 0 < tripCost L := by unfold tripCost; positivity

theorem tripSlope_pos (hL : 0 < L) (j : ℕ) : 0 < tripSlope L j := by
  unfold tripSlope
  positivity

theorem tripScale_pos (j : ℕ) : 0 < tripScale j := by
  apply lt_of_lt_of_le _ (tripScale_bounds j).1
  unfold clockScale
  positivity

theorem tripSlope_fine (hL : 0 < L) (j : ℕ) :
    L * (j+1) ≤ tripSlope L j * tripScale j := by
  have ha : (1:ℝ) + j*(1/20:ℝ) ≤ (1+1/20:ℝ)^j := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, Nat.cast_succ]; linarith only [ih, Nat.cast_nonneg (α := ℝ) j]
  calc
    _ ≤ L * (20 * (1+1/20:ℝ)^j) := mul_le_mul_of_nonneg_left (by linarith) hL.le
    _ = tripSlope L j * (clockScale j / 4) := by
      unfold tripSlope clockScale
      rw [show (1+1/20:ℝ) = (7/5)*(3/4) by norm_num,mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (tripScale_bounds j).1 (tripSlope_pos hL j).le

theorem tripSlope_pay (L : ℝ) (j : ℕ) :
    (tripSlope L j)^2 / 2^j ≤ (2560*L)^2 := by
  unfold tripSlope
  rw [mul_pow,← pow_mul,mul_comm j, pow_mul,mul_div_assoc,← div_pow]
  apply mul_le_of_le_one_right (sq_nonneg _)
  exact pow_le_one₀ (by norm_num) (by norm_num)

variable {T D : ℕ}

def tripFactor (h : T = 2^D) (L : ℝ) (e : ClockBlock D) (t : Fin T) : ℝ :=
  if (e.time h).active t then tripSlope L e.level else 0

def tripCharge (h : T = 2^D) (L : ℝ) (e : ClockBlock D) (t : Fin T) :=
  2 * (2^2*(4*π)^2 + (tripFactor h L e t)^2 * (4*π)^2)

theorem tripFactor_sq (h : T = 2^D) (e : ClockBlock D) :
    (∑ t, (tripFactor h L e t)^2) ≤ T * (2560*L)^2 := by
  calc
    _ = (∑ t, if (e.time h).active t then (1:ℝ) else 0) * (tripSlope L e.level)^2 := by
      rw [sum_mul]
      refine sum_congr rfl fun t _ ↦ ?_
      unfold tripFactor
      split <;> simp
    _ = T * ((tripSlope L e.level)^2 / 2^e.level) := by rw [e.duration]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (tripSlope_pay L _) (Nat.cast_nonneg T)

theorem tripCharge_bound (h : T = 2^D) (e : ClockBlock D) (hs : 0 < s)
    (ht : T*s*tripCost L ≤ 1) :
    2*s*(∑ t, tripCharge h L e t) ≤ 1 := by
  simp only [tripCharge,← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← sum_mul]
  refine le_trans ?_ ht
  unfold tripCost
  have hh := mul_le_mul_of_nonneg_left (tripFactor_sq (L := L) h e)
    (show 0 ≤ 4*s*(4*π)^2 by positivity)
  linarith only [hh]

end CoulombBEC
