module

public import CoulombBEC.PredictableBet

/-!
# Quadratic lower bound on the expected logarithm of the tilted comparison density
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {N : ℕ} {A : Type} [Fintype A] [Zero A] [DecidableEq A]
  {M : (Fin N → A) → ℝ} {ζ : A → ℝ} {a z : ℝ}

theorem small_bet (ha : |a| ≤ 1) (hz : |z| ≤ 1) :
    0 < 1 + a*z/4 ∧ a*z/4 - a^2/8 ≤ log (1 + a*z/4) := by
  let t := a*z/4
  have hab : |a*z| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hz).trans ha
  have ht : -(1/2) ≤ t := by unfold t; linarith only [(abs_le.mp hab).1]
  have hp : 0 < 1+t := by linarith
  have hq : t^2 ≤ a^2/16 := by
    have h : z^2 ≤ 1 := by nlinarith only [(abs_le.mp hz).1,(abs_le.mp hz).2]
    unfold t
    nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg a)]
  refine ⟨hp,le_trans (b:=t-2*t^2) (by change t - a^2/8 ≤ _; linarith only [hq])
    (le_trans ?_ (one_sub_inv_le_log_of_pos hp))⟩
  rw [le_sub_comm,← one_div,div_le_iff₀ hp]
  nlinarith only [mul_nonneg (show 0 ≤ 1+2*t by linarith) (sq_nonneg t)]

def driftCost (M : (Fin N → A) → ℝ) (ζ : A → ℝ) (i : Fin N) :=
  𝔼 x, M x * (trackDrift M ζ i x)^2

theorem driftCost_nn (hm : ∀ x, 0 < M x) (ζ : A → ℝ) (i : Fin N) :
    0 ≤ driftCost M ζ i :=
  Finset.expect_nonneg fun x _ ↦ mul_nonneg (hm x).le (sq_nonneg _)

theorem log_gain (hm : ∀ x, 0 < M x) (hz : ∀ a, |ζ a| ≤ 1) (i : Fin N) :
    driftCost M ζ i / 8 ≤ 𝔼 x, M x * log (tiltBet M ζ i x) := by
  have h (x) := (small_bet (trackDrift_bound hm hz i x) (hz (x i))).2
  refine le_trans ?_ (expect_le_expect (s:=univ) fun x _ ↦
    mul_le_mul_of_nonneg_left (h x) (hm x).le)
  simp_rw [mul_sub,← mul_div_assoc,expect_sub_distrib,← expect_div]
  rw [drift_own hm]
  unfold driftCost
  exact le_of_eq (by ring)

end CoulombBEC
