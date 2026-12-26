module

public import CoulombBEC.FaceProduct
public import CoulombBEC.MultiplierVariation
public import CoulombBEC.TransverseError

/-!
# Small local variance of the self-transfer via the fitted first difference
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

variable [Fintype A] {u : A → ℝ} {R : Family N A → Prop} {M : ℝ} {f : Family N A → ℝ}

def variation (w : A → ℝ) (f : Family N A → ℝ) :=
  𝔼 Y, ((crowd w Y - 1) * f Y) ^ 2

theorem reconstitute (R : Family N A → Prop) (hu : (𝔼 x, u x) = 1) (f : Family N A → ℝ) :
    square (shift u u (restrict R f) - restrict R f) ≤
      2*(variation u f + square (dissipate u (restrict R f))) := by
  let g := restrict R f
  let y := fun Y ↦ (crowd u Y-1)*g Y
  have hx : shift u u g-g = y-dissipate u g := by
    funext Y
    simp only [Pi.sub_apply,y,dissipation hu]
    ring
  have hy : square y ≤ variation u f := by
    rw [square_eq]
    apply expect_le_expect
    intro Y _
    by_cases hr : R Y
    · simp [y,g,restrict,flag_yes hr]
    simp [y,g,restrict,flag_no hr,sq_nonneg]
  rw [hx]
  exact (square_sep ..).trans (mul_le_mul_of_nonneg_left (add_le_add hy le_rfl) zero_le_two)

theorem Cut.dissipate_bound (h : Cut R u u M) (hu : (𝔼 x, u x) = 1) (hs : rms f ≤ 2)
    {U : ℝ} (hb : ∀ x, u x ≤ U) {a : Kernel N A} {δ c η : ℝ}
    (ha : Adapted u a δ c) (hη : 0 < η) :
    square (dissipate u (restrict R f)) ≤ M * errorMean u f a +
      ((M*δ+η)*jump u u f + ((M*c+2*(U/N)*δ)^2/η)*(M*4)) := by
  let g := restrict R f
  have hl := restricted R f
  have hm := h.positive
  have hd := h.multiplier_le hu hl hη (ha.avg h hu)
    (fun Y p hy _ ↦ ha.change_bound h hu hb Y p hy)
  have hh : square g ≤ 4 := (square_upper ((rms_restrict R f).trans hs)).trans_eq (by norm_num)
  apply (payoff (mult u a * g) _).trans
  refine add_le_add ((h.fit hl a).trans (mul_le_mul_of_nonneg_left (h.restrict_error f a) hm))
    (hd.trans (add_le_add ?_ ?_))
  · exact mul_le_mul_of_nonneg_left (h.jump_le f)
      (add_nonneg (mul_nonneg hm ha.nn) hη.le)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh hm) (by positivity)

end Turn

end CoulombBEC
