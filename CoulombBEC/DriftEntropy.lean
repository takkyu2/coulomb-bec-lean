module

public import CoulombBEC.WagerCost
public import CoulombBEC.TraceCost

/-!
# An entropy budget valid simultaneously for every subset of endpoints
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {N : ℕ} {A : Type} [Fintype A] [Zero A] [DecidableEq A]
  {M : (Fin N → A) → ℝ} {p ζ : A → ℝ} {c : ℝ}

theorem log_test {m q b : ℝ} (hm : 0 < m) (hq : 0 < q) (hb : 0 < b) :
    m * log b ≤ m * log (m/q) + q*b - m := by
  have hh := log_le_sub_one_of_pos (div_pos (mul_pos hq hb) hm)
  rw [log_div (mul_pos hq hb).ne' hm.ne',log_mul hq.ne' hb.ne'] at hh
  have ht := mul_le_mul_of_nonneg_right hh hm.le
  rw [sub_mul (q*b/m),div_mul_cancel₀ _ hm.ne'] at ht
  rw [log_div hm.ne' hq.ne']
  linarith only [ht]

theorem drift_entropy (hm : ∀ x, 0 < M x) (hp : ∀ a, 0 < p a)
    (hz : ∀ a, |ζ a| ≤ 1) (h0 : (𝔼 a, p a * ζ a) = 0) (hc : 0 < c) :
    (∑ i, driftCost M ζ i) / 8 ≤
      (𝔼 x, M x * log (M x / (c * ∏ j, p (x j)))) +
        c * (𝔼 x : Fin N → A, ∏ j, p (x j)) - 𝔼 x, M x := by
  have ht (x : Fin N → A) :
      (∑ i, M x * log (tiltBet M ζ i x)) ≤
      M x * log (M x / (c * ∏ j, p (x j))) +
        c * ((∏ j, p (x j)) * ∏ j, tiltBet M ζ j x) - M x := by
    have h (i : Fin N) : 0 < tiltBet M ζ i x :=
      (small_bet (trackDrift_bound hm hz i x) (hz _)).1
    rw [← mul_sum,← log_prod (fun i _ ↦ (h i).ne'),← mul_assoc c]
    exact log_test (hm x) (mul_pos hc (prod_pos fun _ _ ↦ hp _)) (prod_pos fun i _ ↦ h i)
  have hu := expect_le_expect (s:=univ) (fun x _ ↦ ht x)
  rw [avg_sum,expect_sub_distrib,expect_add_distrib,← mul_expect,tilt_fair h0] at hu
  rw [sum_div]
  exact (sum_le_sum fun i _ ↦ log_gain hm hz i).trans hu

end CoulombBEC
