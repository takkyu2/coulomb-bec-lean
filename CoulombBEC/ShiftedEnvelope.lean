module

public import CoulombBEC.SmoothEnvelope

/-!
# Controlling both orientations of a force multiplier uniformly in the cutoff
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {u v t x y E A : ℝ}

theorem slope_algebra (hu : 0 ≤ u) (hv : 0 ≤ v) (hE : 1 ≤ E)
    (huv : 1+u ≤ E*(1+v)) (hvu : 1+v ≤ E*(1+u))
    (hx : (1+u)^6 * u * x^2 ≤ t * A) (hy : (1+v)^6 * v * y^2 ≤ t * A) :
    (1+u)^5 * u * v * (x+y)^2 ≤ 4 * E^6 * t * A := by
  have he : 0 ≤ E := zero_le_one.trans hE
  have h1 : (1+u)^5 * u * v * x^2 ≤ E^6 * t * A := by
    have hv' : v ≤ E^6 * (1+u) := (le_add_of_nonneg_left zero_le_one).trans
      (hvu.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hE (by decide : 6 ≠ (0:ℕ))) (by positivity)))
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hv' (by positivity : 0 ≤ (1+u)^5 * u)) (sq_nonneg x)).trans ?_
    linear_combination E^6 * hx
  have h2 : (1+u)^5 * u * v * y^2 ≤ E^6 * t * A := by
    have hu' : (1+u)^5 * u ≤ E^6 * (1+v)^6 := by
      rw [← mul_pow]
      apply le_trans _ (pow_le_pow_left₀ (by positivity) huv 6)
      rw [show (6:ℕ) = 5+1 from rfl,pow_succ]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu' hv) (sq_nonneg y)).trans ?_
    linear_combination E^6 * hy
  have h := mul_le_mul_of_nonneg_left (sq_sum_bound x y)
    (by positivity : 0 ≤ (1+u)^5 * u * v)
  linarith only [h,h1,h2]

variable {ℓ R L : ℝ} {p q : Wave}

def modeFactor (ℓ : ℝ) (p : Wave) := 2 * (1+energy ℓ p)

theorem modeFactor_ge (ℓ : ℝ) (p : Wave) : 1 ≤ modeFactor ℓ p := by
  unfold modeFactor
  linarith [energy_nonneg ℓ p]

theorem modeFactor_shift (ℓ : ℝ) (p q : Wave) :
    1+energy ℓ (p-q) ≤ modeFactor ℓ p * (1+energy ℓ q) := by
  unfold modeFactor
  linarith only [energy_para ℓ p q,energy_nonneg ℓ (p+q),
    mul_nonneg (energy_nonneg ℓ p) (energy_nonneg ℓ q)]

theorem finiteProj_decay (hl : 0 < ℓ) (hr : 0 < R) (L : ℝ) (p q : Wave) :
    (1+energy ℓ q)^6 * energy ℓ q * finiteProj ℓ R L p q ^ 2 ≤
      energy ℓ p * smoothSize R := by
  have := energy_nonneg ℓ q
  rw [finiteProj,mul_pow]
  exact (mul_le_mul (projection_sq hl p q) (finiteFactor_le hr ℓ L q)
    (by positivity) (energy_nonneg _ _)).trans_eq' (by ring)

def slopeCostAt (ℓ R : ℝ) (p : Wave) :=
  4 * modeFactor ℓ p ^ 6 * energy ℓ p * smoothSize R

theorem finitePair_decay (hl : 0 < ℓ) (hr : 0 < R) (L : ℝ) (p q : Wave) :
    (1+energy ℓ q)^5 * energy ℓ q * energy ℓ (p-q) * finitePair ℓ R L p q ^ 2 ≤
      slopeCostAt ℓ R p := by
  have hs := modeFactor_shift ℓ p (p-q)
  rw [sub_sub_cancel] at hs
  exact slope_algebra (energy_nonneg _ _) (energy_nonneg _ _)
    (modeFactor_ge ℓ p) hs (modeFactor_shift ℓ p q)
      (finiteProj_decay hl hr L p q) (finiteProj_decay hl hr L p (p-q))

end CoulombBEC
