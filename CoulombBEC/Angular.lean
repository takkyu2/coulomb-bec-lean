module

public import CoulombBEC.Velocity

/-!
# Uniform second difference of the Coulomb angular multiplier
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

def angular (ℓ : ℝ) (p q : Wave) := green ℓ q * twiceDot ℓ p q ^ 2

def curvature (ℓ : ℝ) (p q : Wave) :=
  angular ℓ p (q + p) + angular ℓ p (q - p) - 2 * angular ℓ p q

theorem angular_bounds (ℓ : ℝ) (p q : Wave) :
    0 ≤ angular ℓ p q ∧ angular ℓ p q ≤ 4 * energy ℓ p := by
  refine ⟨mul_nonneg (green_nonneg _ _) (sq_nonneg _), ?_⟩
  refine (mul_le_mul_of_nonneg_left (twiceDot_bound ℓ p q) (green_nonneg ℓ q)).trans ?_
  by_cases h : energy ℓ q = 0
  · rw [h, mul_zero, mul_zero, mul_zero]
    exact mul_nonneg (by norm_num) (energy_nonneg _ _)
  rw [green]
  exact le_of_eq (by field_simp)

variable {ℓ : ℝ} {p : Wave}

theorem angular_mul (hℓ : 0 < ℓ) (p q : Wave) :
    energy ℓ q * angular ℓ p q = twiceDot ℓ p q ^ 2 := by
  rw [angular, ← mul_assoc, green_poisson hℓ]
  by_cases h : q = 0 <;> simp [h]

theorem curvature_zero (hℓ : 0 < ℓ) (hp : p ≠ 0) :
    curvature ℓ p 0 = 8 * energy ℓ p := by
  have h := energy_pos hℓ hp
  simp only [curvature, angular, zero_add, zero_sub, twiceDot_neg, twiceDot_self, green_neg,
    green_zero, zero_mul, mul_zero, sub_zero]
  rw [green]
  field_simp
  ring

private theorem curvature_scalar {u t c x y z : ℝ} (hu : 0 ≤ u) (ht : 0 < t)
    (hc : c ^ 2 ≤ 4 * (t * u)) (hx : 0 ≤ x ∧ x ≤ 4 * t) (hy : 0 ≤ y ∧ y ≤ 4 * t)
    (h0 : u * z = c ^ 2) (h1 : (u + t + c) * x = (c + 2 * t) ^ 2)
    (h2 : (u + t - c) * y = (c - 2 * t) ^ 2) :
    u * |x + y - 2 * z| ≤ 24 * t ^ 2 := by
  have h3 : (u + t) * (x - y) = c * (8 * t - x - y) := by linarith
  have h4 : u * (x + y - 2 * z) = t * (8 * t - x - y) - c * (x - y) := by linarith
  have he : (u + t) * (u * (x + y - 2 * z)) =
      ((u + t) * t - c ^ 2) * (8 * t - x - y) := by
    rw [h4]
    linear_combination -c * h3
  apply (mul_le_mul_iff_right₀ (add_pos_of_nonneg_of_pos hu ht)).mp
  rw [show (u + t) * (u * |x + y - 2 * z|) = |(u + t) * (u * (x + y - 2 * z))| by
    rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_pos (add_pos_of_nonneg_of_pos hu ht)],
    he, abs_mul]
  have hk : |(u + t) * t - c ^ 2| ≤ (u + t) * (3 * t) := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg t, mul_nonneg hu ht.le, sq_nonneg c]
  have hl : |8 * t - x - y| ≤ 8 * t := by rw [abs_le]; constructor <;> linarith
  exact (mul_le_mul hk hl (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem curvature_bound (hℓ : 0 < ℓ) (hp : p ≠ 0) {q : Wave} (hq : q ≠ 0) :
    |curvature ℓ p q| ≤ 24 * energy ℓ p ^ 2 * green ℓ q := by
  rw [green, ← mul_div_assoc, mul_one, le_div_iff₀' (energy_pos hℓ hq)]
  refine curvature_scalar (energy_nonneg ℓ q) (energy_pos hℓ hp) (twiceDot_bound ℓ p q)
    (angular_bounds ℓ p (q + p)) (angular_bounds ℓ p (q - p)) (angular_mul hℓ p q) ?_ ?_
  · have h := angular_mul hℓ p (q + p)
    rw [energy_shift, velocity, ← add_assoc, twiceDot_add, twiceDot_self] at h
    exact h
  have h := angular_mul hℓ p (q - p)
  rw [twiceDot_sub, twiceDot_self] at h
  have he : energy ℓ (q - p) = energy ℓ q + energy ℓ p - twiceDot ℓ p q := by
    rw [sub_eq_add_neg, energy_shift, velocity, energy_neg, twiceDot_neg_left]
    ring
  rwa [he] at h

end CoulombBEC
