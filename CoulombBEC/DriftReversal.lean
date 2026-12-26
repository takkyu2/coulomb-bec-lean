module

public import CoulombBEC.DriftMultiplier
public import CoulombBEC.DriftSpeed

/-!
# Sharing one draw between the outward and returning parts
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace Sway

variable {n m : ℕ} [NeZero n]

def rowSum (a b : ℕ → Floor n) (Y : Draw (m+1)) :=
  ∑ i ∈ range (m+2), fall (a i) (b i + drift n Y i)

def returnSum (a b : ℕ → Floor n) (Y : Draw (m+1)) :=
  ∑ i ∈ range (m+2), fall (a i) (b i + drift n Y (time m i))

def opposite (m : ℕ) (a : ℕ → Floor n) := fun i ↦ a (m+1-i)

omit [NeZero n] in
theorem return_le (a b : ℕ → Floor n) (Y : Draw (m+1)) :
    returnSum a b Y ≤ rowSum a b Y + rowSum (opposite m a) (opposite m b) Y := by
  unfold returnSum rowSum
  rw [← sum_range_reflect (fun i ↦ fall (opposite m a i) (opposite m b i + drift n Y i)),
    ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have := mem_range.mp hi
  simp only [opposite,show m+2-1-i=m+1-i by omega,show m+1-(m+1-i)=i by omega,time]
  rcases min_choice i (m+1-i) with h | h
  · rw [h]
    exact le_add_of_nonneg_right (fall_pos _ _).le
  rw [h]
  exact le_add_of_nonneg_left (fall_pos _ _).le

theorem exp_pair {u x y : ℝ} (h : 2*u ≤ x+y) :
    exp u ≤ 1/2 * (exp x + exp y) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [← exp_nat_mul]
  push_cast
  refine (exp_le_exp.mpr h).trans ?_
  rw [exp_add]
  nlinarith only [sq_nonneg (exp x - exp y)]

theorem return_exp (a b : ℕ → Floor n) (hw : m+1 ≤ n) :
    (𝔼 Y : Draw (m+1), exp (charge/2 * returnSum a b Y)) ≤ 2 := by
  have hh (x y : ℕ → Floor n) :
      (𝔼 Y : Draw (m+1), exp (charge * rowSum x y Y)) ≤ 2 :=
    half_exp x y le_rfl hw
  have ht := add_le_add (hh a b) (hh (opposite m a) (opposite m b))
  rw [← expect_add_distrib] at ht
  apply le_trans _ (show (1/2:ℝ) * (𝔼 Y : Draw (m+1), (exp (charge * rowSum a b Y) +
    exp (charge * rowSum (opposite m a) (opposite m b) Y))) ≤ 2 by linarith only [ht])
  rw [mul_expect]
  exact expect_le_expect fun Y _ ↦ exp_pair (by
    linarith only [mul_le_mul_of_nonneg_left (return_le a b Y) charge_pos.le])

end Sway

end CoulombBEC
