module

public import CoulombBEC.Corridor
public import CoulombBEC.LaneScores

/-!
# Bounding the physical reference score by the projected sum and endpoint distance
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace Corridor

open Sway

variable {n m k : ℕ} [NeZero n] {g : Gate} {b : Box} (C : Corridor g b n m)

def core := ∑ i ∈ range (m+2), fall (C.one.trace i) (C.two.trace i)
def outside := (C.left C.flat).endGap (C.right C.flat)
def endsFee := decay 1 C.outside

theorem transverse (i : ℕ) :
    (Sway.reach (C.one.trace i) (C.two.trace i):ℝ) ≤ (C.left C.flat).gap (C.right C.flat) i := by
  rw [Curve.gap,spatial,left,right,C.stay,C.stay,Sway.reach,Nat.cast_max]
  have hd (j : Fin 3) := lower_cell b.side_pos C.grid.one
    (C.one.lifted i 0) (C.two.lifted i 0) j
  apply max_le
  · simpa [Lane.lifted] using hd 1
  simpa [Lane.lifted] using hd 2

theorem core_nn : 0 ≤ C.core := sum_nonneg fun _ _ ↦ (fall_pos _ _).le
theorem endsFee_pos : 0 < C.endsFee := decay.pos _ (Curve.endGap_nn ..)
theorem endsFee_le : C.endsFee ≤ 1 := decay.le_one _ (Curve.endGap_nn ..)

theorem compress : C.reference ≤ 9*C.endsFee + C.core := by
  apply (Curve.score_bound (C.left C.flat) (C.right C.flat)).trans
  exact add_le_add le_rfl (sum_le_sum fun i _ ↦ decay.mono _ (Nat.cast_nonneg _) (C.transverse i))

theorem compress_le : C.reference ≤ 9 + C.core :=
  C.compress.trans (by linarith only [C.endsFee_le])

theorem at_level {i : ℕ} (hi : i ≤ m+1) :
    decay 2 ((C.left C.flat).gap (C.right C.flat) i) ≤ C.core :=
  (decay.mono 2 (Nat.cast_nonneg _) (C.transverse i)).trans
    (single_le_sum (f:=fun t ↦ fall (C.one.trace t) (C.two.trace t))
      (fun _ _ ↦ (fall_pos _ _).le) (mem_range.mpr (Nat.lt_succ_of_le hi)))

end Corridor

end CoulombBEC
