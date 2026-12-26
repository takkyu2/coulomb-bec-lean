module

public import CoulombBEC.SlabComparison
public import CoulombBEC.NormalizedMoves

/-!
# Using the path comparison in the scalar loss budget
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

theorem normalized (h : j.Screened E g K P) (hv : j.Valid E) (hτ : 0 < τ)
    (hb : 1/2 ≤ j.shortMean) (hc : A.Bounded R M)
    (hs : Preserves R (Turn.toll A.input A.output)) (hd : ∀ x, A.input x * A.output x = 0) :
    let f := Turn.restrict R (j.arrival E)
    let r := j.devOne E A.input A.output f
    let s := j.devTwo E A.input A.output f
    positiveLoss f (once A.input A.output f r) (twice A.input A.output f r s) ≤
      4*(Transit.cost g K τ / b.density * Frame.damped k + 4*M^2*refuse g b.density) := by
  intro f r s
  have hp : 0 < j.shortMean := by linarith
  have hl := A.comparison h hc
  let a := j.firstMove E A.input A.output
  let b' := j.secondMove E A.input A.output
  have he : positiveLoss f (Turn.restrict R a) (Turn.restrict R b') =
      (𝔼 Y, flag (R Y) * max (a Y^2 - j.arrival E Y*b' Y) 0) := by
    refine expect_congr rfl fun Y _ ↦ ?_
    by_cases hr : R Y
    · simp [f,Turn.restrict,flag_yes hr]
    simp [f,Turn.restrict,flag_no hr]
  dsimp only [a,b'] at he
  rw [once_move hv hτ hp.ne' hs,twice_move hv hτ hp.ne' hs hd,loss_scale] at he
  have hx : (1/2:ℝ)^2 * positiveLoss f (once A.input A.output f r)
      (twice A.input A.output f r s) ≤ _ :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hb 2) (Turn.loss_nn ..)).trans
      (he.le.trans hl)
  linarith only [hx]

end Slabs

end PathGrid

end CoulombBEC
