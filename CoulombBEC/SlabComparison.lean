module

public import CoulombBEC.RejectionNorm

/-!
# The positive-part bound for the entire transfer including rejected trajectories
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

theorem comparison (h : j.Screened E g K P) (hc : A.Bounded R M) :
    (𝔼 Y, flag (R Y) * max (j.firstMove E A.input A.output Y^2 -
      j.arrival E Y * j.secondMove E A.input A.output Y) 0) ≤
      Transit.cost g K τ / b.density * Frame.damped k + 4*M^2*refuse g b.density := by
  let G := j.firstMove E A.input A.output
  let X := Turn.restrict R G
  let D := Turn.restrict R (G - A.issued E)
  let T := fun Y ↦ j.arrival E Y * j.secondMove E A.input A.output Y
  have he (Y) : flag (R Y)*max (G Y^2-T Y) 0 ≤
      max (A.issued E Y^2-T Y) 0 + 2*(X Y*D Y) := by
    by_cases hr : R Y
    · simp only [X,D,Turn.restrict,hr,flag_yes trivial,one_mul,Pi.sub_apply,← mul_assoc]
      exact lost (A.issued_nn h) (A.issued_le h) T Y
    simp only [X,D,Turn.restrict,flag_no hr,zero_mul,mul_zero,add_zero]
    exact le_max_right _ _
  apply (expect_le_expect (s:=univ) (fun Y _ ↦ he Y)).trans
  rw [expect_add_distrib,← mul_expect]
  exact add_le_add (A.issued_error h) ((mul_le_mul_of_nonneg_left
    (rms_pair_le (A.full_norm h hc) (A.lost_norm h hc)) zero_le_two).trans_eq (by ring))

end Slabs

end PathGrid

end CoulombBEC
