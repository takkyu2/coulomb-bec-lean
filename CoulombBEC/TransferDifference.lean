module

public import CoulombBEC.TransferSlot

/-!
# The averaged squared difference and the transfer quadratic form
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

variable [Fintype A]

def gap (u v : A → ℝ) (f : Family N A → ℝ) :=
  𝔼 i, 𝔼 Y, (slot u i f Y - slot v i f Y)^2

theorem gap_nn (u v : A → ℝ) (f : Family N A → ℝ) : 0 ≤ gap u v f :=
  Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦ sq_nonneg _

variable [Nonempty A]

theorem bracket_action (u v : A → ℝ) (f g : Family N A → ℝ) (i : Fin N) :
    bracket f (action u v i g) = bracket (slot v i f) (slot u i g) := by
  rw [bracket,avg_update i]
  apply expect_congr rfl
  intro Y _
  change (𝔼 x, f (change Y (i,x)) * action u v i g (change Y (i,x))) =
    slot v i f Y * slot u i g Y
  rw [slot,expect_mul]
  refine expect_congr rfl fun x _ ↦ ?_
  rw [action,slot_flat]
  simp only [change,Function.update_self]
  ring

theorem bracket_shift (u v : A → ℝ) (f g : Family N A → ℝ) :
    bracket f (shift u v g) = 𝔼 i, bracket (slot v i f) (slot u i g) := by
  simp_rw [← bracket_action,bracket,shift_action,mul_expect]
  rw [Finset.expect_comm]

theorem shift_pos (u : A → ℝ) (f : Family N A → ℝ) :
    0 ≤ bracket f (shift u u f) := by
  rw [bracket_shift]
  exact Finset.expect_nonneg fun _ _ ↦ square_nn _

theorem gap_id (u v : A → ℝ) (f : Family N A → ℝ) :
    gap u v f = bracket f (shift u u f) - 2*bracket f (shift u v f) +
      bracket f (shift v v f) := by
  rw [bracket_shift,bracket_shift,bracket_shift]
  simp only [gap,bracket,mul_expect,← expect_sub_distrib,← expect_add_distrib]
  exact expect_congr rfl fun i _ ↦ expect_congr rfl fun Y _ ↦ by ring

end Turn

end CoulombBEC
