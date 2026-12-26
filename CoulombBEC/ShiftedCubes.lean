module

public import CoulombBEC.CutoffLipschitz

/-!
# Lifting radial Lipschitz control through the sixth power of the momentum
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

namespace Zoom

variable {u v t x y A B H : ℝ}

theorem cube_error (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : 0 ≤ t) (huv : u ≤ 4*(1+v))
    (hg : (u-v)^2 ≤ 2*t*(u+v)) (hy : (1+v)^6 * y^2 ≤ A) :
    ((v^3-u^3)*y)^2 ≤ 10*21^2*t*A := by
  have hh : v ≤ 1+v := le_add_of_nonneg_left zero_le_one
  have h₁ : u^2 + u*v + v^2 ≤ 21 * (1+v)^2 := by
    refine le_trans (b := (4*(1+v))^2 + (4*(1+v))*(1+v) + (1+v)^2) (by gcongr) ?_
    exact le_of_eq (by ring)
  have h₂ : (v-u)^2 ≤ 10*t*(1+v) := by
    rw [sub_sq_comm]
    exact hg.trans ((mul_le_mul_of_nonneg_left (show u+v ≤ 5*(1+v) by linarith)
      (by positivity : 0 ≤ 2*t)).trans_eq (by ring))
  have h₃ : (1+v)^5*y^2 ≤ A :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith : 1 ≤ 1+v)
      (by decide : 5 ≤ (6:ℕ))) (sq_nonneg _)).trans hy
  rw [show v^3-u^3 = (v-u)*(u^2+u*v+v^2) by ring,mul_pow,mul_pow]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul h₂ (pow_le_pow_left₀ (by positivity) h₁ 2)
    (sq_nonneg _) (by positivity)) (sq_nonneg y)).trans ?_
  linear_combination 10*21^2*t*h₃

theorem factor_error (hu : 0 ≤ u) (ht : 0 ≤ t) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hx : (x-y)^2 ≤ A*t) (hy : (u^3*x - v^3*y)^2 ≤ B*t)
    (hv : ((v^3-u^3)*y)^2 ≤ H*t) (hH : 0 ≤ H) :
    (1+u)^5 * u * (x-y)^2 ≤ 64*(A+2*(B+H))*t := by
  have h₁ : (1+u)^5 * u ≤ (1+u)^6 := by
    rw [show (6:ℕ) = 5+1 from rfl,pow_succ]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  refine (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)).trans ?_
  rcases le_total u 1 with h|h
  · refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (by linarith : 1+u ≤ 2) 6) (sq_nonneg _)).trans ?_
    linear_combination 64*hx + 128*mul_nonneg (add_nonneg hB hH) ht
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by linarith : 1+u ≤ 2*u) 6) (sq_nonneg _)).trans ?_
  linear_combination 64*sq_sum_bound (u^3*x-v^3*y) ((v^3-u^3)*y) + 128*hy + 128*hv + 64*mul_nonneg hA ht

end Zoom

end CoulombBEC
