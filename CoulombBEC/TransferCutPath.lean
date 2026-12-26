module

public import CoulombBEC.TransferNorm

/-!
# Uniformly bounded transfers and the common population cutoff
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

variable [Fintype A]

structure Clamp (R : Family N A → Prop) (u v : A → ℝ) (M : ℝ)  : Prop extends Cut R u v M where
  sourceCut : Cut R u u M
  targetCut : Cut R v v M
  disjoint : ∀ x, u x * v x = 0

variable {R : Family N A → Prop} {u v : A → ℝ} {M : ℝ} {f : Family N A → ℝ}

theorem Cut.keep (h : Cut R u v M) (hf : Lives R f) : Lives R (shift u v f) := hf.run h.stable

theorem Cut.upper (h : Cut R u v M) (hf : Lives R f) :
    square (shift u v f) ≤ M^2 * square f := square_rms (h.applies hf)

theorem Cut.form (h : Cut R u v M) (hf : Lives R f) :
    bracket f (shift u v f) ≤ M * square f := by
  apply (le_trans (le_abs_self _) (bracket_cs ..)).trans
  rw [← rms_square,sq,mul_left_comm M]
  exact mul_le_mul_of_nonneg_left (h.applies hf) (rms_nn _)

theorem Clamp.square_product (h : Clamp R u v M) (hf : Lives R f) (hs : Bosonic f) :
    square (shift u v (shift v u f)-f) ≤
      4*M^2*square (shift u u f-f) + 4*square (shift v v f-f) +
        2*(kappa N u)^2*(M^2*square f) := by
  have hh := h.targetCut.upper ((h.sourceCut.keep hf).sub hf)
  rw [shift_sub] at hh
  rw [hs.product h.disjoint,add_sub_right_comm]
  apply (square_pair _ _).trans
  rw [square_scale]
  have hh' := square_pair (shift v v (shift u u f)-shift v v f) (shift v v f-f)
  rw [sub_add_sub_cancel] at hh'
  linarith only [hh',hh,mul_le_mul_of_nonneg_left (h.targetCut.upper hf) (sq_nonneg (kappa N u))]

end Turn

end CoulombBEC
