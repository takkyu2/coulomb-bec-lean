module

public import CoulombBEC.Velocity
public import CoulombBEC.Angular

/-!
# Cancellation between the two orientations of a longitudinal Coulomb force
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

variable {ℓ P : ℝ} {p q : Wave}

/-- Fourier coefficient with one labelled particle kept first. -/
def projectionK (ℓ : ℝ) (p q : Wave) := twiceDot ℓ p q / (2 * energy ℓ q)

theorem projection_sq (hℓ : 0 < ℓ) (p q : Wave) :
    energy ℓ q * projectionK ℓ p q ^ 2 ≤ energy ℓ p := by
  by_cases hq : q = 0
  · simpa [hq] using energy_nonneg ℓ p
  have := energy_pos hℓ hq
  rw [projectionK,div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left (twiceDot_bound ℓ p q) this.le]

theorem energy_minus (ℓ : ℝ) (p q : Wave) :
    energy ℓ (p-q) = energy ℓ p + energy ℓ q - twiceDot ℓ p q := by
  rw [sub_eq_add_neg,energy_shift,velocity,energy_neg,twiceDot_neg_left,twiceDot_symm ℓ q p]
  ring

theorem projection_formula (hℓ : 0 < ℓ) (p : Wave) (hq : q ≠ 0) :
    2 * energy ℓ q * projectionK ℓ p q =
      energy ℓ q + energy ℓ p - energy ℓ (p-q) := by
  have := energy_pos hℓ hq
  rw [projectionK,mul_div_cancel₀ _ (by positivity),energy_minus]
  ring

theorem orientation_scalar {u v w x y : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hx : 2*u*x = u + w - v) (hy : 2*v*y = v + w - u)
    (h : (u+v-w)^2 ≤ 4*(u*v)) : u*v*(x+y)^2 ≤ w^2 := by
  have he : 2*u*v*(x+y) = (u+v)*w - (u-v)^2 := by
    linear_combination v*hx + u*hy
  have hh : (2*u*v*(x+y))^2 ≤ 4*u*v*w^2 := by
    rw [he]
    linear_combination (u-v)^2 * h
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 4*u*v)).mp
  nlinarith only [hh]

theorem pair_projection (hℓ : 0 < ℓ) {p q : Wave} (hq : q ≠ 0) (hr : p-q ≠ 0) :
    energy ℓ q * energy ℓ (p-q) * (projectionK ℓ p q + projectionK ℓ p (p-q))^2 ≤
    energy ℓ p ^ 2 := by
  have hy := projection_formula hℓ p hr
  rw [sub_sub_cancel] at hy
  refine orientation_scalar (energy_pos hℓ hq) (energy_pos hℓ hr)
    (projection_formula hℓ p hq) hy ?_
  have he : energy ℓ q + energy ℓ (p-q) - energy ℓ p = - twiceDot ℓ q (p-q) := by
    have hh := energy_shift ℓ q (p-q)
    rw [sub_add_cancel, velocity] at hh
    linarith
  rw [he,neg_sq]
  exact twiceDot_bound ℓ q (p-q)

theorem radius_difference_sq (ℓ : ℝ) (p q : Wave) :
    (energy ℓ q - energy ℓ (p-q))^2 ≤ 2 * energy ℓ p * (energy ℓ q + energy ℓ (p-q)) := by
  rw [energy_minus]
  nlinarith only [twiceDot_bound ℓ p q, sq_nonneg (energy ℓ p)]

end CoulombBEC
