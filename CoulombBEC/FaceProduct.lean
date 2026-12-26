module

public import CoulombBEC.FaceDirichlet

/-!
# Weighted product rule with one factor of the local jump
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

variable [Fintype A] {u : A → ℝ} {R : Family N A → Prop} {M : ℝ} {f : Family N A → ℝ}

omit [Fintype A] in
theorem small_drop {a b c D : ℝ} (ha : |a| ≤ c) (hd : |b-a| ≤ D)
    {η : ℝ} (hη : 0 < η) (x y : ℝ) :
    (b*x-a*y)*(x-y) ≤ (c+η)*(x-y)^2 + (D^2/η)*x^2 := by
  have hh : (b-a)^2 ≤ D^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd 2
  have hl := mul_le_mul_of_nonneg_right ((le_abs_self _).trans ha) (sq_nonneg (x-y))
  have hu : (b-a)*x*(x-y) ≤ η*(x-y)^2 + (D^2/η)*x^2 := by
    apply (mul_le_mul_iff_right₀ hη).mp
    rw [mul_add,← mul_assoc η (D^2/η),mul_div_cancel₀ _ hη.ne']
    linarith only [sq_nonneg (η*(x-y)-(b-a)*x),mul_le_mul_of_nonneg_right hh (sq_nonneg x),
      sq_nonneg (η*(x-y)),sq_nonneg (D*x)]
  linarith only [hu,hl]

theorem Cut.multiplier_le (h : Cut R u u M) (hu : (𝔼 x, u x) = 1) (hf : Lives R f)
    {a : Family N A → ℝ} {c D η : ℝ} (hη : 0 < η)
    (ha : ∀ Y, R Y → |a Y| ≤ c)
    (hd : ∀ Y p, R Y → toll u u Y p ≠ 0 → |drop a Y p| ≤ D) :
    2*bracket (a*f) (dissipate u f) ≤ (c+η)*jump u u f + (D^2/η)*(M*square f) := by
  have hh : edge u u (fun Y _ ↦ f Y^2) ≤ M*square f := by
    rw [edge_mass u hu,square_eq,mul_expect]
    refine expect_le_expect fun Y _ ↦ ?_
    by_cases hy : R Y
    · exact mul_le_mul_of_nonneg_right (h.cap₁ _ hy) (sq_nonneg _)
    simp [hf Y hy]
  rw [drop_twice]
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ D^2/η)))
  simp only [jump,edge,mul_expect,← expect_add_distrib]
  refine expect_le_expect fun Y _ ↦ expect_le_expect fun p _ ↦ ?_
  by_cases ht : toll u u Y p = 0
  · simp only [ht,zero_mul,mul_zero,add_zero,le_refl]
  by_cases hy : R Y
  · have hb := small_drop (ha _ ((h.stable Y p ht).mpr hy)) (hd Y p hy ht)
      hη (f Y) (f (change Y p))
    simp only [drop,Pi.mul_apply]
    rw [mul_left_comm (c+η),mul_left_comm (D^2/η),← mul_add]
    exact mul_le_mul_of_nonneg_left hb (toll_nn h.start h.finish ..)
  have hn := mt (h.stable Y p ht).mp hy
  simp [drop,hf Y hy,hf _ hn]

end Turn

end CoulombBEC
