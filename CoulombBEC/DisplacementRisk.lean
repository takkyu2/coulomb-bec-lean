module

public import CoulombBEC.DisplacedLevels

/-!
# A summable weight for potential ambiguity of the two displacements
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

def Gate.leeway (g : Gate) := 2+g.fringe+6*g.tube

theorem Gate.fringe_pos (g : Gate) : 0 < g.fringe := g.zone_pos.trans_le g.zone_le
theorem Gate.leeway_pos (g : Gate) : 0 < g.leeway := by
  have := g.fringe_pos
  have := g.tube_large
  unfold leeway
  positivity

namespace Corridor

variable {b : Box} {n m : ℕ} [NeZero n] {g : Gate} {τ : ℝ}
    {j : PathGrid b τ} {Y : j.Point} {x : j.Tracks} {p : j.Path}
    {d f : Detour n m} {r : Rides n m} {U : Finset (Roof.Node n)}
    (C : Corridor g b n m)

def risk (v : ZMod n) :=
  if v.val < m then g.leeway^2 * decay 2 (C.sep C.still (v.val+1)) else 0

theorem risk_nn (v) : 0 ≤ C.risk v := by
  rw [risk]
  split
  · exact mul_nonneg (sq_nonneg _) (decay.pos _ (C.sep_nn ..)).le
  exact le_rfl

theorem risk_sum : ∑ v, C.risk v ≤ g.leeway^2 * C.reference := by
  let S := univ.filter fun v : ZMod n ↦ v.val < m
  have hl : Set.InjOn (fun v : ZMod n ↦ v.val+1) ↑S := by
    intro i _ k _ hi
    have he : i.val = k.val := Nat.add_right_cancel hi
    simpa using congrArg (fun v : ℕ ↦ (v:ZMod n)) he
  have he := (C.left C.still.1).score_cover (C.right C.still.2) hl (by
    intro i hi
    have : i.val < m := (mem_filter.mp hi).2
    exact Nat.le_succ_of_le this)
  simp only [risk,← sum_filter,← mul_sum]
  exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

include C in
theorem val_slot (i : Fin m) : (i.val:ZMod n).val = i.val := by
  have := C.one.size
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]

theorem risk_slot (i : Fin m) :
    C.risk i.val = g.leeway^2 * decay 2 (C.sep C.still (i.val+1)) := by
  rw [risk,C.val_slot,ite_eq_left i.isLt]

def height (p : j.Path) (i : Fin m) := (C.watch j).high p i.val

def exceptional (p : j.Path) := (C.watch j).exceptional C.risk p

theorem distant {i : Fin m} (hh : 0 < C.height p i)
    (hn : ¬ C.exceptional p i.val) :
    g.leeway*C.height p i < 1+C.sep C.still (i.val+1) := by
  have he : C.risk i.val * (C.height p i:ℝ)^2 < 1 := lt_of_not_ge (fun h ↦ hn ⟨hh,h⟩)
  have hp := C.sep_nn C.still (i.val+1)
  rw [C.risk_slot,decay,← mul_div_assoc,mul_one,div_mul_eq_mul_div,← mul_pow,
    div_lt_one (by positivity)] at he
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) he

end Corridor

end CoulombBEC
