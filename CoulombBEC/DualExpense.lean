module

public import CoulombBEC.NearAndShared

/-!
# A geometry-only multiplier on the reconstructed path, uniform over the picks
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

variable {r : (C.seats d).Pick} {s : (D.seats f).Pick}
  (h : (C.seats d).Ranked r l) (k : (D.seats f).Ranked s l)

def reconstructed (a : Fin b.N) (u : j.Tracks) :=
  bringHome (j.secondEnd Y C.tag a C.dest D.dest) u

def nearExpense (p : j.Path) :=
  Pairing.relayConstant g.tube g.tube / b.density *
    ((C.route d).score (D.route f) +
      flag (C.billed D d f) * (10 * C.payment D d f p (C.nearSet D d f))) +
  4*g.inverse b * (C.nearSet D d f).card

def fee (p : j.Path) (H : Finset (Fin m)) :=
  C.nearExpense D d f p + C.impact D d f p H

omit [NeZero n] [NeZero m] in
theorem power_fee (g : Gate) (b : Box) (m : ℕ) :
    (1+2*g.inverse b)^(m+m) ≤ exp (4*g.inverse b*m) := by
  have hv := g.inverse_pos b
  have he : 1+2*g.inverse b ≤ exp (2*g.inverse b) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  refine (pow_le_pow_left₀ (by positivity) he _).trans_eq ?_
  rw [← Real.exp_nat_mul,Nat.cast_add]
  congr 1
  ring

theorem fee_bound (hτ : 0 < τ) (hl : 1 < b.side/2) (u : j.Tracks) :
    let X := C.duo D d f h k
    let t := C.nearSet D d f
    let a := X.one.other X.two
    let H := (C.seats d).hits (D.seats f) r s
    exp (X.cost ((C.routed D d f h k).contacts
      (zero_lt_one.trans_le g.tube_large)).subset g.t g.tube g.pairLevel u) *
        (1+2*g.inverse b)^(t.card+t.card) ≤
      exp (C.fee D d f (C.reconstructed D a u) H) := by
  intro X t a H
  let p := C.reconstructed D a u
  have hb := (C.routed D d f h k).total hl g.tube_large hτ g.t g.pairLevel u
  have hp := Pairing.relayConstant_pos g.tube_large g.tube_large
  refine le_trans (mul_le_mul_of_nonneg_left (power_fee g b t.card) (exp_pos _).le) ?_
  rw [← exp_add,Real.exp_le_exp]
  refine (add_le_add_left hb _).trans ?_
  rw [fee,nearExpense,add_right_comm]
  refine add_le_add (add_le_add_left ?_ _) (C.shared_tally D d f h k hτ p)
  exact mul_le_mul_of_nonneg_left
    (add_le_add_right (C.nearby_tally D d f h k hτ p) _) (div_pos hp b.density_pos).le

end PathGrid.Crossing

end CoulombBEC
