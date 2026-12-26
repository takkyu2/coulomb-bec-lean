module

public import CoulombBEC.PairCorrection

/-!
# Restoring the normalizing factors and paying the arrival-point contribution
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

variable [Fintype A] {u v : A → ℝ} {R : Family N A → Prop} {M : ℝ}
    {c d : Tags N A} {a : Twins N A} {f : Family N A → ℝ}

theorem deposit_le (hf : Lives R f) (hs : square f ≤ 4)
    {w : A → ℝ} {D : ℝ} (hd : 0 ≤ D) (hm : 0 ≤ M)
    (h : ∀ Y, R Y → table u a Y ≤ M * (8*D + 2*tab w d Y)) :
    deposited u f a ≤ M * (32*D + 2*invoice w f d) := by
  have hx : deposited u f a ≤ M * (8*D*square f + 2*invoice w f d) := by
    rw [square_eq,invoice,mul_expect,mul_expect,← expect_add_distrib,mul_expect]
    refine expect_le_expect fun Y _ ↦ ?_
    by_cases hy : R Y
    · exact (mul_le_mul_of_nonneg_left (h Y hy) (sq_nonneg (f Y))).trans_eq (by ring)
    simp [hf Y hy]
  exact hx.trans (mul_le_mul_of_nonneg_left (add_le_add
    ((mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 8*D)).trans_eq (by ring)) le_rfl) hm)

theorem inverse_bounds {p : ℝ} (hp : 1/2 ≤ p) :
    p⁻¹^2 ≤ 4 ∧ (p^2)⁻¹ ≤ 4 ∧ ((p^2)⁻¹)^2 ≤ 16 := by
  have ht : 0 < p := by linarith
  have hh : (p^2)⁻¹ ≤ 4 := (inv_le_iff_one_le_mul₀ (by positivity)).mpr
    (by linarith only [pow_le_pow_left₀ (by norm_num) hp 2])
  exact ⟨by rw [inv_pow]; exact hh,hh,(pow_le_pow_left₀ (by positivity) hh 2).trans_eq (by norm_num)⟩

end Turn

end CoulombBEC
