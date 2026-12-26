module

public import CoulombBEC.SlabIntegral
public import CoulombBEC.MeanNorms

/-!
# Norm estimates for the discarded trajectories in a common sector
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ E : ℝ} {j : PathGrid b τ} {F : FieldFn b.N}

namespace Slabs

open Turn Sway

variable {g : Gate} {K : ℝ} {n m k : ℕ} [NeZero n] {P : Frame n m k}
    (A : j.Slabs g K P)

variable [NeZero m] {R : j.Point → Prop} {M : ℝ}

def Bounded (R : j.Point → Prop) (M : ℝ) :=
  ∀ z : Pick m k, Cut R (A.transit z).start (A.transit z).finish M

variable (h : j.Screened E g K P) (hc : A.Bounded R M)
include h hc

theorem full_norm :
    rms (Turn.restrict R (j.firstMove E A.input A.output)) ≤ M*2 := by
  have hp : 0 ≤ M := (hc (Classical.arbitrary _)).positive
  have he (Y) : Turn.restrict R (j.firstMove E A.input A.output) Y =
      𝔼 z, Turn.restrict R ((A.transit z).complete E) Y := by
    simp only [Turn.restrict,← mul_expect,A.avg_complete]
  rw [funext he]
  apply rms_mean (by positivity)
  intro z
  let W := A.transit z
  have hl (Y) : 0 ≤ W.complete E Y :=
    (W.accepted_nn h.toUsable Y).trans (W.complete_lo h.toUsable Y)
  refine le_trans ?_ ((hc z).norm (j.arrival E) |>.trans (mul_le_mul_of_nonneg_left h.arrival hp))
  exact rms_order (fun Y ↦ mul_nonneg (flag_nn _) (hl _))
    (fun Y ↦ mul_le_mul_of_nonneg_left (W.complete_hi h.toUsable Y) (flag_nn _))

theorem lost_norm :
    rms (Turn.restrict R (j.firstMove E A.input A.output - A.issued E)) ≤ M*refuse g b.density := by
  have hp : 0 ≤ M := (hc (Classical.arbitrary _)).positive
  have he (Y) : Turn.restrict R (j.firstMove E A.input A.output - A.issued E) Y =
      𝔼 z, Turn.restrict R ((A.transit z).complete E - (A.transit z).accepted E) Y := by
    simp only [Turn.restrict,Pi.sub_apply,← mul_expect,expect_sub_distrib,A.avg_complete,issued]
  rw [funext he]
  apply rms_mean (mul_nonneg hp (refuse_nn ..))
  intro z
  let W := A.transit z
  have hr : rms (W.skip E) ≤ refuse g b.density := h.refused z
  refine le_trans ?_ ((hc z).norm (W.skip E) |>.trans (mul_le_mul_of_nonneg_left hr hp))
  exact rms_order (fun Y ↦ mul_nonneg (flag_nn _) (sub_nonneg.mpr (W.complete_lo h.toUsable Y)))
    (fun Y ↦ mul_le_mul_of_nonneg_left
      (sub_le_iff_le_add'.mpr (W.complete_loss h.toUsable Y)) (flag_nn _))

end Slabs

end PathGrid

end CoulombBEC
