module

public import CoulombBEC.AreaCount

/-!
# Controlling the change of a particle count between the ends of a path
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {Q : Type} [Fintype Q] {ℓ r t x y : ℝ}

theorem halfTail_ratio (hr : 0 ≤ r) (ht : 0 ≤ t) (hx : 0 ≤ x) (ha : t ≤ r+x) :
    halfTail 3 r ≤ exp (4*x) * halfTail 3 t := by
  have h₁ : 1+t ≤ (1+r) * exp x := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp x) (by linarith))
    nlinarith only [ha,mul_nonneg hr hx]
  have h₂ : √(1+t) ≤ √(1+r) * exp x := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by positivity),mul_pow,sq_sqrt (by positivity)]
    exact h₁.trans (mul_le_mul_of_nonneg_left
      (le_self_pow₀ (one_le_exp hx) (by norm_num)) (by positivity))
  unfold halfTail
  rw [← mul_div_assoc, mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ 3) h₂
    (by positivity) (by positivity)).trans_eq ?_
  rw [show exp (4*x) = exp x ^ 4 by rw [← exp_nat_mul]; norm_num]
  ring

theorem halfPile_ratio (hl : 0 < ℓ) (z : Q → Site) (u v : Site) :
    halfPile ℓ 3 z v ≤ exp (4*siteRadius ℓ (v-u)) * halfPile ℓ 3 z u := by
  rw [halfPile,halfPile,mul_sum]
  refine sum_le_sum fun q _ ↦ halfTail_ratio (radius_nn hl _) (radius_nn hl _)
    (radius_nn hl _) ?_
  have hh := siteRadius_sub hl u (z q) v
  rw [← siteRadius_neg ℓ (u-v),neg_sub,← siteRadius_neg ℓ (z q-v),neg_sub] at hh
  rwa [add_comm]

def TransportWeight (ℓ : ℝ) (g : Site → ℝ) :=
  (∀ u, 0 ≤ g u) ∧ ∀ u v, g v ≤ √(g u) * √(g v) * exp (2*siteRadius ℓ (v-u))

theorem halfPile_transport (hl : 0 < ℓ) (z : Q → Site) :
    TransportWeight ℓ (halfPile ℓ 3 z) := by
  refine ⟨halfPile_nn hl _ _,fun u v ↦ ?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt (halfPile_nn hl _ _ _),sq_sqrt (halfPile_nn hl _ _ _),
    sq (exp _),← exp_add,show 2*siteRadius ℓ (v-u) + 2*siteRadius ℓ (v-u) =
      4*siteRadius ℓ (v-u) by ring]
  rw [sq (halfPile ℓ 3 z v)]
  refine (mul_le_mul_of_nonneg_right (halfPile_ratio hl z u v) (halfPile_nn hl 3 z v)).trans_eq ?_
  ring

theorem exp_linear {B : ℝ} (hx : 0 ≤ x) (hb : x ≤ B) :
    exp x ≤ 1 + exp B * x := by
  have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (-x)) (exp_pos x).le
  rw [← exp_add,add_neg_cancel,exp_zero] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right (exp_le_exp.mpr hb) hx]

end CoulombBEC
