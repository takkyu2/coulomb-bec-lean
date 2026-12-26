module

public import CoulombBEC.WitnessRisk

/-!
# Summability of all nonempty witness records with a location dependent threshold
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Roof

variable {b : ℕ} {a r : ℝ} {J : ZMod b → ℝ} {t : ℕ}

theorem exp_half (u : ℕ) : exp (-(u:ℝ)) ≤ (1/2:ℝ)^u := by
  rw [exp_neg,one_div,inv_pow]
  have h : (2:ℝ) ≤ exp 1 := by linarith only [exp_one_gt_d9]
  apply (inv_le_inv₀ (exp_pos _) (by positivity)).mpr
  simpa only [← exp_nat_mul,mul_one] using pow_le_pow_left₀ (by norm_num) h u

theorem half_series (N : ℕ) : ∑ i ∈ range N, (1/2:ℝ)^i ≤ 2 := by
  linarith only [geom_sum_mul (1/2:ℝ) N,pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) N]

theorem excursion_charge (ha : 0 ≤ a) (hr : 0 ≤ r) {u : ℕ} (hu : 0 < u)
    (he : 1 ≤ r * (u:ℝ)^2) :
    exp (-(a+3) * u) ≤ exp (-a) * r * (1/2:ℝ)^u := by
  have hu' : (1:ℝ) ≤ u := by exact_mod_cast hu
  have h₂ : (u:ℝ)^2 ≤ exp (2*u) := by
    rw [two_mul,exp_add,← sq]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith only [add_one_le_exp (u:ℝ)]) _
  calc
    _ ≤ exp (-(a+3) * u) * (r * exp (2*u)) :=
      le_mul_of_one_le_right (exp_pos _).le (he.trans (mul_le_mul_of_nonneg_left h₂ hr))
    _ = exp (-(a*u)) * r * exp (-(u:ℝ)) := by
      rw [mul_left_comm,← exp_add,mul_comm (exp (-(a*u))),mul_assoc,← exp_add]
      congr 2
      ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (neg_le_neg (le_mul_of_one_le_right ha hu'))) hr)
      (exp_half u) (exp_pos _).le (by positivity)

def sites (J : ZMod b → ℝ) (t : ℕ) [NeZero b] :=
  ((univ : Finset (ZMod b)) ×ˢ range (b*t+1)).filter fun x ↦
    0 < x.2 ∧ 1 ≤ J x.1 * (x.2:ℝ)^2

variable [NeZero b] {x : Node b}

theorem at_site : x ∈ sites J t ↔ x.2 ≤ b*t ∧ 0 < x.2 ∧ 1 ≤ J x.1 * (x.2:ℝ)^2 := by
  simp only [sites,mem_filter,mem_product,mem_univ,true_and,mem_range,Nat.lt_succ_iff]

theorem sites_sum (ha : 0 ≤ a) (hj : ∀ i, 0 ≤ J i) (t : ℕ) :
    (∑ x ∈ sites J t, exp (-(a+3) * x.2)) ≤ 2 * exp (-a) * ∑ i, J i := by
  have h (x : Node b) (hx : x ∈ sites J t) := excursion_charge ha (hj x.1)
    (at_site.mp hx).2.1 (at_site.mp hx).2.2
  refine (sum_le_sum h).trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun x _ _ ↦ mul_nonneg (mul_nonneg (exp_pos _).le (hj x.1)) (by positivity))).trans ?_)
  rw [sum_product,mul_sum]
  exact sum_le_sum fun i _ ↦ by
    simp only [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (half_series _) (mul_nonneg (exp_pos _).le (hj i))).trans_eq
      (by ring)

end Roof

end CoulombBEC
