module

public import CoulombBEC.PointwiseTransfer

/-!
# The missing negative part from positivity of the transfer kernel
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

variable [Fintype A] {R : Family N A → Prop} {u v : A → ℝ} {M : ℝ} {f : Family N A → ℝ}

theorem Cut.shift_mono (h : Cut R u v M) {g : Family N A → ℝ} (he : ∀ Y, f Y ≤ g Y)
    (Y : Family N A) : shift u v f Y ≤ shift u v g Y :=
  expect_le_expect fun p _ ↦ mul_le_mul_of_nonneg_left (he (change Y p))
    (mul_nonneg (h.finish _) (h.start _))

theorem Cut.plus_le (h : Cut R u v M) (f : Family N A → ℝ) (Y : Family N A) :
    plus f (shift u v f) Y ≤ |shift u v (shift u v f) Y - f Y| +
      shift u v (plus (shift u v f) f) Y := by
  have h1 := h.shift_mono (f:=shift u v f - f) (g:=plus (shift u v f) f)
    (fun _ ↦ le_max_left ..) Y
  rw [shift_sub,Pi.sub_apply] at h1
  have h2 : 0 ≤ shift u v (plus (shift u v f) f) Y :=
    Finset.expect_nonneg fun _ _ ↦ mul_nonneg (mul_nonneg (h.finish _) (h.start _))
      (le_max_right ..)
  exact max_le (by linarith only [h1,neg_le_abs (shift u v (shift u v f) Y - f Y)])
    (add_nonneg (abs_nonneg _) h2)

theorem Cut.minus_bound (h : Cut R u v M) (hf : Lives R f) :
    square (shift u v f-f) ≤ (1+2*M^2)*square (plus (shift u v f) f) +
      2*square (shift u v (shift u v f)-f) := by
  have hg := hf.run h.stable
  have hl : Lives R (plus (shift u v f) f) := fun Y hy ↦ by
    rw [plus,hf Y hy,show shift u v f Y = 0 from hg Y hy,sub_zero,max_self]
  let a := fun Y ↦ |shift u v (shift u v f) Y - f Y|
  let b := shift u v (plus (shift u v f) f)
  have hx : square a = square (shift u v (shift u v f)-f) := by
    simp only [square_eq,a,sq_abs,Pi.sub_apply]
  have ht : square (plus f (shift u v f)) ≤ square (a+b) :=
    square_dominance (fun _ ↦ le_max_right ..) (h.plus_le f)
  rw [square_sides]
  have hb : square b ≤ M^2 * square (plus (shift u v f) f) := square_rms (h.applies hl)
  linarith only [ht,square_pair a b,hx,hb]

end Turn

end CoulombBEC
