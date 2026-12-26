module

public import CoulombBEC.OneTransfer

/-!
# A nonnegative bound on the lost part of the one-step transfer
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ E : ℝ} {j : PathGrid b τ} {F : FieldFn b.N}

namespace Transit

open Turn

variable {g : Gate} {K : ℝ} {n m : ℕ} [NeZero n] {Y : j.Point}
    {p q : Move b.N j.Vertex} {x : j.Tracks} (P Q : j.Transit g K n m)

variable [NeZero m]

def complete (E : ℝ) (Y : j.Point) := 𝔼 p, P.raw E Y p

variable (h : j.Usable E g K n)
include h

omit [NeZero m] in
theorem skip_nn (Y : j.Point) : 0 ≤ P.skip E Y :=
  flux_nn h.valid h.time _ fun _ ↦ flag_nn _

omit [NeZero m] in
theorem raw_lost (Y : j.Point) (p : Move b.N j.Vertex) :
    P.raw E Y p ≤ P.marked E Y p + P.fee Y p * P.skip E (change Y p) := by
  by_cases ha : P.fee Y p ≠ 0
  · rw [raw,marked,skip,transported,← mul_add,← flux_add]
    apply mul_le_mul_of_nonneg_left _ (P.fee_nn ..)
    apply flux_mono h.valid h.time
    intro x
    by_cases he : P.lane.reject g j (bringHome (change Y p) x)
    · rw [flag_yes he]
      exact (show j.retained (x p.1) ≤ 1 from flag_le _).trans
        (le_add_of_nonneg_left (mul_nonneg (flag_nn _) (flag_nn _)))
    have hs : P.lane.accepts g j Y x :=
      (P.crossing ha).accepted h.scale.usable h.scale.large x he
    rw [flag_yes hs,one_mul,flag_no he,add_zero]
  simp [raw,marked,not_not.mp ha]

theorem complete_lo (Y : j.Point) : P.accepted E Y ≤ P.complete E Y := by
  rw [P.accepted_eq h]
  exact expect_le_expect fun p _ ↦ P.raw_lo h Y p

omit [NeZero m] in
theorem complete_hi (Y : j.Point) : P.complete E Y ≤ run P.fee (j.arrival E) Y :=
  expect_le_expect fun p _ ↦ P.raw_hi h Y p

theorem complete_loss (Y : j.Point) :
    P.complete E Y ≤ P.accepted E Y + run P.fee (P.skip E) Y := by
  rw [P.accepted_eq h,run,← expect_add_distrib]
  exact expect_le_expect fun p _ ↦ P.raw_lost h Y p

end Transit

end PathGrid

end CoulombBEC
