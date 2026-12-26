module

public import CoulombBEC.TransferInputs

/-!
# Removing the reversed transfer with a common cutoff
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

namespace Input

variable [Fintype A] [Nonempty A]
variable {R : Family N A → Prop} {u v : A → ℝ} {M : ℝ} {f r s : Family N A → ℝ} {e : ℝ}
    (a : Input R u v M f r s e)
include a

theorem two_bound : square (shift u v (shift u v f)-f) ≤ twoCost M * e := by
  have hb := a.clamp.toCut.upper ((a.clamp.toCut.keep a.lives).sub
    (a.clamp.toCut.reverse.keep a.lives))
  have he := hb.trans (mul_le_mul_of_nonneg_left a.skew_bound (sq_nonneg _))
  rw [shift_sub] at he
  have ha := square_pair (shift u v (shift u v f)-shift u v (shift v u f))
    (shift u v (shift v u f)-f)
  rw [sub_add_sub_cancel] at ha
  have hx : (kappa N u)^2*(M^2*square f) ≤ e * (M^2 * 4) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a.size (sq_nonneg _))
      (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right a.atomSq (by positivity))
  unfold twoCost
  linarith only [he,ha,a.clamp.square_product a.lives a.symmetric,
    mul_le_mul_of_nonneg_left a.left (sq_nonneg M),a.right,hx]

theorem marked_bound : square (twice u v f r s-f) ≤ markedCost M * e := by
  unfold twice
  rw [add_assoc,add_sub_right_comm]
  apply (square_pair _ _).trans
  have ht := square_pair ((2:ℝ) • shift u v r) s
  rw [square_scale] at ht
  unfold markedCost
  linarith only [a.two_bound,ht,a.clamp.toCut.upper a.first,
    mul_le_mul_of_nonneg_left a.single (sq_nonneg M),a.double]

theorem recover : gap u v f ≤ recoverCost M * e := by
  have hh := square_plus a.positive (shift u v f) r (twice u v f r s)
  rw [← once] at hh
  have hg : square (plus (shift u v f) f) ≤ 4*(2+markedCost M)*e := by
    linarith only [hh,a.compare,a.single,a.marked_bound]
  unfold recoverCost
  linarith only [a.symmetric.recover_gap a.clamp.disjoint,a.left,a.right,a.two_bound,
    a.clamp.toCut.minus_bound a.lives,mul_le_mul_of_nonneg_left hg
      (by positivity : 0 ≤ 1 + 2*M^2)]

end Input

end Turn

end CoulombBEC
