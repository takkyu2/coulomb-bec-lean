module

public import CoulombBEC.ConcreteTransfer

/-!
# Positive two-score comparison before restricting the recovered displacement codes
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid.Crossing

variable {b : Box} {τ : ℝ} {j : PathGrid b τ} {n m : ℕ} [NeZero n] [NeZero m]
  {g : Gate} {Y : j.Point} {l : Fin b.N → ℕ} {x y : j.Tracks}
  (C D : j.Crossing g Y n m) (d f : Detour n m)

def joint (a : Fin b.N) (u : j.Tracks) :=
  ∑ d, ∑ f, C.dual D d f a u

theorem joint_nn (a : Fin b.N) (u : j.Tracks) : 0 ≤ C.joint D a u :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ C.dual_nn D _ _ a u

theorem score_bound {e : ℝ} (he : j.Valid e) (hτ : 0 < τ) (hl : 1 < b.side/2)
    (hj : j.Prepared g.t g.tube g.tube (movementPrice g.tube g.pairLevel)) :
    j.flux e Y (fun x ↦ C.score e x * D.score e x) ≤
      ∑ a ∈ C.partners D, j.flux e (j.secondEnd Y C.tag a C.dest D.dest) (C.joint D a) := by
  unfold score joint
  rw [flux_mul]
  refine le_trans (sum_le_sum fun d _ ↦ sum_le_sum fun f _ ↦ C.dual_bound D d f he hτ hl hj) ?_
  simp only [flux_finset]
  conv_rhs =>
    rw [sum_comm]
    enter [2,d]
    rw [sum_comm]

end PathGrid.Crossing

end CoulombBEC
