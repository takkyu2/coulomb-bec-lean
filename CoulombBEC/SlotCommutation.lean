module

public import CoulombBEC.ExchangeSlots

/-!
# Exact product with the adjoint, including the equal-label term
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

variable [Fintype A]

theorem shift_twice (a b c d : A → ℝ) (f : Family N A → ℝ) (Y : Family N A) :
    shift a b (shift c d f) Y = 𝔼 i, 𝔼 j, action a b i (action c d j f) Y := by
  rw [shift_action]
  refine expect_congr rfl fun i _ ↦ ?_
  simp only [action,slot,shift_action,mul_expect]
  rw [Finset.expect_comm]

theorem Bosonic.product {f : Family N A → ℝ} (hf : Bosonic f) {u v : A → ℝ}
    (h : ∀ x, u x * v x = 0) :
    shift u v (shift v u f) = shift v v (shift u u f) + kappa N u • shift v v f := by
  funext Y
  rw [shift_twice,Pi.add_apply,shift_twice,Pi.smul_apply,smul_eq_mul,shift_action,mul_expect,
    ← expect_add_distrib]
  refine expect_congr rfl fun i _ ↦ ?_
  have he : ∀ j, action u v i (action v u j f) Y = action v v i (action u u j f) Y +
      (if i = j then square u * action v v i f Y else 0) := by
    intro j
    split
    · subst j
      rw [self_action,separate_action h,zero_add]
    · rw [hf.exchange u v Y (by assumption),add_zero]
  simp_rw [he,expect_add_distrib]
  congr 1
  simp [expect_eq_sum_div_card,kappa,div_mul_eq_mul_div]

end Turn

end CoulombBEC
