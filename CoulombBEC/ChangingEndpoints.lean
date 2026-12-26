module

public import CoulombBEC.BoundedConditioning

/-!
# Removing the difference of the two endpoint amplitudes at fixed particle number
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ E : ℝ} {j : PathGrid b τ} {F : FieldFn b.N}

theorem arrival_change (hτ : 0 < τ) (ht : τ ≤ 1) (K : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in refinements b τ E F, ∀ H : j.Point → ℝ, (∀ z, 0 ≤ H z) → (∀ z, H z ≤ K) →
      (𝔼 z, j.arrival E z ^ 2 * H z) ≤ 2*(𝔼 z, j.atEnd E z * H z) + δ := by
  have he := ((grid_error b τ E F).const_mul 10 |>.pow 2).mul_const |K|
  simp only [mul_zero,zero_pow (by decide : 2 ≠ 0),zero_mul] at he
  filter_upwards [grid_ready b τ E F, he.eventually_le_const hδ] with j hj he H hn hu
  have hy (z : j.Point) : j.arrival E z^2 * H z ≤
      2*(j.atEnd E z * H z) + (j.arrival E - j.u) z ^ 2 * |K| := by
    have hh := mul_le_mul_of_nonneg_left ((hu z).trans (le_abs_self K))
      (sq_nonneg ((j.arrival E - j.u) z))
    rw [marginal_eq]
    simp only [Pi.sub_apply] at hh ⊢
    linarith only [hh,mul_nonneg (sq_nonneg (j.u z)) (hn z)]
  apply (expect_le_expect fun z _ ↦ hy z).trans
  rw [expect_add_distrib,← mul_expect,← expect_mul,← rms_sq]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (rms_nn _)
    (arrival_bound hj.1 hτ ht) _) (abs_nonneg K)).trans he)

end PathGrid

end CoulombBEC
