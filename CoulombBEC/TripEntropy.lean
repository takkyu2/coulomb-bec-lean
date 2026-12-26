module

public import CoulombBEC.TripWitness

/-!
# Total weight of the dyadic intervals and their angular tests
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {D : ℕ} {L : ℝ}

def tripFee (L : ℝ) (w : TripWitness D) := L * (w.1.level + 1)

theorem clock_penalty (hL : 3 ≤ L) (D : ℕ) :
    (∑ e : ClockBlock D, exp (-(L*(e.level+1)))) ≤ 2 * exp (-L) := by
  have h₁ : 2 * exp (-L) ≤ 1/2 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    linarith only [hL,add_one_le_exp L]
  have h₂ (m : ℕ) : (∑ j ∈ range m, (2*exp (-L))^j) ≤ 2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ',show (2*exp (-L))^0 = 1 by simp]
      simp_rw [pow_succ,← sum_mul]
      linarith only [mul_le_mul_of_nonneg_right ih (show 0 ≤ 2*exp (-L) by positivity),h₁]
  rw [Fintype.sum_sigma]
  refine le_trans (b := (∑ j ∈ range (D+1), (2*exp (-L))^j)*exp (-L)) ?_
    (mul_le_mul_of_nonneg_right (h₂ _) (exp_pos _).le)
  rw [← Fin.sum_univ_eq_sum_range,sum_mul]
  refine le_of_eq (sum_congr rfl fun j _ ↦ ?_)
  simp only [ClockBlock.level,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,
    Nat.cast_ofNat,mul_pow,← exp_nat_mul,mul_assoc,← exp_add]
  congr 2
  ring

theorem trip_penalty (hL : 3 ≤ L) (D : ℕ) :
    (∑ w : TripWitness D, exp (-tripFee L w)) ≤ 288 * exp (-L) := by
  rw [Fintype.sum_prod_type]
  have hh : Fintype.card (DirectionTest × DirectionTest) = 144 := by
    simp [DirectionTest,Fintype.card_prod]
  simp only [tripFee,sum_const,card_univ,hh,nsmul_eq_mul,← mul_sum]
  norm_num
  linarith only [clock_penalty hL D]

end CoulombBEC
