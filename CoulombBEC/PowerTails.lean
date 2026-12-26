module

public import CoulombBEC.SingleCrossing

/-!
# Loss of one power when summing over all longitudinal coordinates
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

def decay (p : ℕ) (r : ℝ) := 1/(1+r)^p

namespace decay

variable {r t A : ℝ} {p : ℕ}

theorem pos (p : ℕ) (hr : 0 ≤ r) : 0 < decay p r := by unfold decay; positivity

theorem le_one (p : ℕ) (hr : 0 ≤ r) : decay p r ≤ 1 := by
  have hh := one_le_pow₀ (le_add_of_nonneg_right (a:=(1:ℝ)) hr) (n:=p)
  exact (one_div_le_one_div_of_le zero_lt_one hh).trans_eq (by norm_num)

theorem mono (p : ℕ) (hr : 0 ≤ r) (ht : r ≤ t) : decay p t ≤ decay p r :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) _)

theorem power (hr : 0 ≤ r) {q : ℕ} (hp : p ≤ q) : decay q r ≤ decay p r :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) hp)

theorem scale (p : ℕ) (hr : 0 ≤ r) (ht : 0 ≤ t) (h : 1+r ≤ A * (1+t)) :
    decay p t ≤ A^p * decay p r := by
  rw [decay,decay,← mul_div_assoc,mul_one,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h _

theorem telescopes (hp : 1 ≤ p) (hr : 0 ≤ r) :
    decay (p+1) r ≤ 2 * (decay p r - decay p (r+1)) := by
  let x := 1+r
  have hx : 1 ≤ x := by unfold x; linarith
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have hm := pow_le_pow_of_le_one (show 0 ≤ x/(x+1) by positivity)
    (show x/(x+1) ≤ 1 from (div_le_one (by positivity)).mpr (by linarith)) hp
  rw [div_pow,pow_one] at hm
  have h : 1/(x+1)^p ≤ (x/(x+1)) / x^p := by
    rw [le_div_iff₀ (by positivity),div_mul_eq_mul_div,one_mul]
    exact hm
  unfold decay
  rw [← add_assoc (1:ℝ) r 1]
  change 1/x^(p+1) ≤ 2 * (1/x^p - 1/(x+1)^p)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_left h _) zero_le_two)
  rw [pow_succ]
  field_simp
  linarith

theorem segment (hp : 1 ≤ p) (hr : 0 ≤ r) (d : ℕ) :
    (∑ i ∈ range d, decay (p+1) (r+i)) ≤ 2 * decay p r := by
  have hh (i : ℕ) (_ : i ∈ range d) : decay (p+1) (r+i) ≤
      2 * (decay p (r+i) - decay p (r+(↑(i+1):ℝ))) := by
    rw [Nat.cast_succ,← add_assoc]
    exact telescopes hp (by positivity)
  have he := sum_le_sum hh
  rw [← mul_sum,sum_range_sub' (fun i ↦ decay p (r+(i:ℕ))),Nat.cast_zero,add_zero] at he
  exact he.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (pos _ (by positivity)).le) zero_le_two)

end decay

end CoulombBEC
