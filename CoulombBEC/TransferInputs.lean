module

public import CoulombBEC.ReverseTransfer
public import CoulombBEC.TransferCutPath

/-!
# A scalar error budget for comparison of the first and second moves
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

def angular (M : ℝ) := 24 + 8*M
def twoCost (M : ℝ) := 2*M^2*angular M + 24*M^2 + 8
def markedCost (M : ℝ) := 2*twoCost M + 16*M^2 + 4
def recoverCost (M : ℝ) := (1+2*M^2)*(4*(2+markedCost M)) + 2*twoCost M + 1

theorem recoverCost_pos {M : ℝ} (h : 0 ≤ M) : 0 < recoverCost M := by
  unfold recoverCost markedCost twoCost angular
  positivity

variable [Fintype A]

structure Input (R : Family N A → Prop) (u v : A → ℝ) (M : ℝ)
    (f r s : Family N A → ℝ) (e : ℝ) : Prop where
  clamp : Clamp R u v M
  lives : Lives R f
  first : Lives R r
  symmetric : Bosonic f
  positive : ∀ Y, 0 ≤ f Y
  size : square f ≤ 4
  atom : kappa N u ≤ e
  atomSq : (kappa N u)^2 ≤ e
  left : square (shift u u f-f) ≤ e
  right : square (shift v v f-f) ≤ e
  single : square r ≤ e
  double : square s ≤ e
  pair : bracket f s ≤ e
  compare : positiveLoss f (once u v f r) (twice u v f r s) ≤ e

namespace Input

variable [Nonempty A]

variable {R : Family N A → Prop} {u v : A → ℝ} {M : ℝ} {f r s : Family N A → ℝ} {e : ℝ}
    (a : Input R u v M f r s e)
include a

theorem skew_bound : square (shift u v f - shift v u f) ≤ angular M * e := by
  have hm := a.clamp.positive
  have hk : kappa N u * bracket f (shift v v f) ≤ e * (M * 4) :=
    mul_le_mul_of_nonneg_left ((a.clamp.targetCut.form a.lives).trans
      (mul_le_mul_of_nonneg_left a.size hm)) (kappa_nn ..) |>.trans
        (mul_le_mul_of_nonneg_right a.atom (by positivity))
  unfold angular
  linarith only [a.symmetric.skew a.clamp.disjoint,loss_delta u v f r s,a.compare,a.pair,a.single,
    absorb_linear (shift u v f - shift v u f) r,hk]

end Input

end Turn

end CoulombBEC
