module

public import CoulombBEC.Infrared

/-!
# A uniform infrared test from translates of two slabs

The integer offsets tested are in the admissible box
[n/4,n/3] × [-n/10,n/10]². We only need three line segments.
Five doublings of the *difference* estimates reach a full period. This avoids
any nonuniform estimates for the first few characters.
-/

@[expose] public section
noncomputable section

open Real Finset

namespace CoulombBEC

def axisCost (n : ℕ) (f : Wave → ℝ) (s : Finset Wave) (i : Fin 3) (r : ℕ) : ℝ :=
  ∑ k ∈ s, f k * (1 - cos (stepAngle n k i * r))

theorem slab_admissible {n r : ℕ} (hn : 96 ≤ n) (hr : r ≤ n / 24) :
    n ≤ 4 * slabStart n ∧ 3 * (slabStart n + r) ≤ n ∧ 10 * r ≤ n := by
  unfold slabStart
  omega

private theorem cost_sub (x y : ℝ) :
    1 - cos (x - y) ≤ 2 * ((1 - cos x) + (1 - cos y)) := by
  rw [cos_sub]
  nlinarith [sin_sq_add_cos_sq x, sin_sq_add_cos_sq y,
    sq_nonneg (cos x + cos y - 2), sq_nonneg (sin x + sin y)]

private theorem cost_add (x y : ℝ) :
    1 - cos (x + y) ≤ 2 * ((1 - cos x) + (1 - cos y)) := by
  simpa only [sub_neg_eq_add, cos_neg] using cost_sub x (-y)

variable {n : ℕ} {f : Wave → ℝ} {s : Finset Wave}

private theorem axis_small (hf : ∀ k ∈ s, 0 ≤ f k) (i : Fin 3) {C : ℝ}
    (h : ∀ r ≤ n / 24, slabCost n f s i r ≤ C) :
    ∀ r ≤ n / 24, axisCost n f s i r ≤ 4 * C := by
  intro r hr
  calc
    _ ≤ 2 * (slabCost n f s i r + slabCost n f s i 0) := by
      unfold axisCost slabCost
      rw [← sum_add_distrib, mul_sum]
      refine sum_le_sum fun k hk ↦ ?_
      simp only [Nat.cast_zero, mul_zero, zero_add, ← mul_add, mul_left_comm (2 : ℝ)]
      apply mul_le_mul_of_nonneg_left _ (hf k hk)
      simpa only [add_sub_cancel_right] using cost_sub
        (stepAngle n k i * r + stepAngle n k 0 * slabStart n) (stepAngle n k 0 * slabStart n)
    _ ≤ _ := by linarith [h r hr, h 0 (Nat.zero_le _)]

private theorem axis_double (hf : ∀ k ∈ s, 0 ≤ f k) (i : Fin 3) {m : ℕ} {C : ℝ}
    (h : ∀ r ≤ m, axisCost n f s i r ≤ C) :
    ∀ r ≤ 2 * m, axisCost n f s i r ≤ 4 * C := by
  intro r hr
  have hadd : (r : ℝ) = ↑(r / 2) + (↑(r - r / 2) : ℝ) := by
    exact_mod_cast (show r = r / 2 + (r - r / 2) by omega)
  calc
    _ ≤ 2 * (axisCost n f s i (r / 2) + axisCost n f s i (r - r / 2)) := by
      unfold axisCost
      rw [← sum_add_distrib, mul_sum]
      refine sum_le_sum fun k hk ↦ ?_
      rw [hadd, mul_add, ← mul_add (f k), mul_left_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left (cost_add _ _) (hf k hk)
    _ ≤ _ := by linarith [h (r / 2) (by omega), h (r - r / 2) (by omega)]

private theorem axis_period (hn : 96 ≤ n) (hf : ∀ k ∈ s, 0 ≤ f k)
    (i : Fin 3) {C : ℝ} (h : ∀ r ≤ n / 24, slabCost n f s i r ≤ C)
    (r : ℕ) (hr : r ∈ range n) : axisCost n f s i r ≤ 4096 * C := by
  have h1 := axis_double hf i (axis_small hf i h)
  have h2 := axis_double hf i h1
  have h3 := axis_double hf i h2
  have h4 := axis_double hf i h3
  have h5 := axis_double hf i h4
  rw [mem_range] at hr
  exact (h5 r (by omega)).trans_eq (by ring)

theorem axis_sum (hn : 0 < n) (k : Wave) (i : Fin 3)
    (hk : k i ≠ 0) (hki : |k i| < (n : ℤ)) :
    ∑ r ∈ range n, (1 - cos (stepAngle n k i * r)) = (n : ℝ) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hstep : ∀ j : ℤ, stepAngle n k i ≠ j * (2 * π) := by
    intro j hj
    unfold stepAngle at hj
    rw [div_eq_iff hn'] at hj
    have he : (k i : ℝ) = (n : ℝ) * j := by
      apply mul_right_cancel₀ (show (2 * π : ℝ) ≠ 0 by positivity)
      exact hj.trans (by ring)
    exact hk (Int.eq_zero_of_abs_lt_dvd ⟨j, by exact_mod_cast he⟩ hki)
  have hsin : sin (n * stepAngle n k i / 2) = 0 := by
    rw [show n * stepAngle n k i / 2 = k i * π by unfold stepAngle; field_simp,
      sin_int_mul_pi]
  have hcos := Real.sum_cos n hstep 0
  simp only [hsin, zero_mul, zero_div, add_zero] at hcos
  simp [sum_sub_distrib, hcos]

/-- The estimate is independent of the box side and of the cardinality of
the tested set. Requiring a nontrivial character excludes the zero mode and
aliasing at multiples of the number of cells. -/
theorem slab_detection (hn : 96 ≤ n) (hf : ∀ k ∈ s, 0 ≤ f k)
    (hk : ∀ k ∈ s, ∃ i, k i ≠ 0 ∧ |k i| < (n : ℤ)) {C : ℝ}
    (h : ∀ i r, r ≤ n / 24 → slabCost n f s i r ≤ C) :
    ∑ k ∈ s, f k ≤ 12288 * C := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply (mul_le_mul_iff_right₀ hn').mp
  calc
    _ ≤ ∑ k ∈ s, ∑ i : Fin 3, ∑ r ∈ range n,
          f k * (1 - cos (stepAngle n k i * r)) := by
      rw [mul_sum]
      refine sum_le_sum fun k hks ↦ ?_
      obtain ⟨i, hne, hlt⟩ := hk k hks
      apply le_trans _ (single_le_sum (f := fun j : Fin 3 ↦ ∑ r ∈ range n,
        f k * (1 - cos (stepAngle n k j * r)))
        (fun j _ ↦ sum_nonneg fun _ _ ↦ mul_nonneg (hf k hks)
          (sub_nonneg.mpr (cos_le_one _))) (mem_univ i))
      rw [← mul_sum, axis_sum (by omega) k i hne hlt, mul_comm]
    _ = ∑ i : Fin 3, ∑ r ∈ range n, axisCost n f s i r := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ ↦ sum_comm
    _ ≤ ∑ _i : Fin 3, ∑ _r ∈ range n, 4096 * C :=
      sum_le_sum fun i _ ↦ sum_le_sum fun r hr ↦ axis_period hn hf i (h i) r hr
    _ = _ := by simp; ring

end CoulombBEC
