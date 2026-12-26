module

public import CoulombBEC.SlotCommutation
public import CoulombBEC.TransferDifference

/-!
# Commutator correction and recovery of the one-particle difference
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

variable [Fintype A] {u v : A → ℝ} {f : Family N A → ℝ}

theorem Bosonic.norm_transfer (hf : Bosonic f) (h : ∀ x, u x * v x = 0) :
    square (shift u v f) = bracket (shift u u f) (shift v v f) +
      kappa N v * bracket f (shift u u f) := by
  rw [square,← shift_adjoint v u,hf.product (fun x ↦ (mul_comm (v x) _).trans (h x)),
    bracket_add,bracket_scale,shift_adjoint]

variable [Nonempty A]

theorem Bosonic.skew (hf : Bosonic f) (h : ∀ x, u x * v x = 0) :
    square (shift u v f - shift v u f) ≤
      2*(square (shift u v f) - bracket f (shift u v (shift u v f))) +
        kappa N u * bracket f (shift v v f) := by
  have rev := hf.norm_transfer (fun x ↦ (mul_comm (v x) _).trans (h x))
  rw [bracket_swap (shift v v f)] at rev
  rw [square_diff,shift_adjoint,bracket_swap _ f]
  linarith only [rev,hf.norm_transfer h,mul_nonneg (kappa_nn N v) (shift_pos u f)]

theorem Bosonic.recover_gap (hf : Bosonic f) (h : ∀ x, u x * v x = 0) :
    gap u v f ≤ square (shift u v f-f) +
      (square (shift u u f-f) + square (shift v v f-f))/2 := by
  have hh := square_nn ((shift u u f-f)+(shift v v f-f))
  rw [square_add,sub_bracket,bracket_sub,bracket_sub,bracket_swap (shift u u f) f] at hh
  rw [gap_id,square_diff,bracket_swap (shift u v f)]
  rw [show bracket f f = square f from rfl] at hh
  linarith only [hh,hf.norm_transfer h,mul_nonneg (kappa_nn N v) (shift_pos u f)]

end Turn

end CoulombBEC
