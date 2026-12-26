module

public import CoulombBEC.Corridor

/-!
# Displacing the two lanes changes their common separation by at most the two local heights
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Corridor

variable {b : Box} {n m : ℕ} [NeZero n] {g : Gate} {τ : ℝ}
    {j : PathGrid b τ} {Y : j.Point} {x : j.Tracks} {p : j.Path}
    {d f : Detour n m} {r : Rides n m} {U : Finset (Roof.Node n)}
    (C : Corridor g b n m)

theorem move_left (d : Detour n m) (i : Fin m) :
    spatial b ((C.left C.flat).loc (i.val+1)) ((C.left d).loc (i.val+1)) ≤
      g.tube * d.level i.val := by
  have hh := Detour.lift_displacement C.grid C.one d (i.val+1)
  rw [d.rise_at i.val i.isLt,← C.stay] at hh
  exact hh

theorem move_right (d : Detour n m) (i : Fin m) :
    spatial b ((C.right C.flat).loc (i.val+1)) ((C.right d).loc (i.val+1)) ≤
      g.tube * d.level i.val := by
  have hh := Detour.lift_displacement C.grid C.two d (i.val+1)
  rw [d.rise_at i.val i.isLt,← C.stay] at hh
  exact hh

theorem sep_shift (r : Rides n m) (i : Fin m) {q : ℕ}
    (ha : r.1.level i.val ≤ q) (hb : r.2.level i.val ≤ q) :
    C.sep C.still (i.val+1) ≤ C.sep r (i.val+1) + 2*g.tube*q := by
  have ht := g.tube_large
  have hu := (C.move_left r.1 i).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ha) (zero_le_one.trans ht))
  have hv := (C.move_right r.2 i).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hb) (zero_le_one.trans ht))
  have hh := spatial.shift b ((C.left C.flat).loc (i.val+1))
    ((C.right C.flat).loc (i.val+1)) ((C.left r.1).loc (i.val+1)) ((C.right r.2).loc (i.val+1))
  unfold sep
  rw [Curve.sep,Curve.sep,← min_add_add_right,C.end_fixed r]
  refine le_min ((min_le_left ..).trans ?_) ((min_le_right ..).trans (le_add_of_nonneg_right ?_))
  · unfold Curve.gap still
    dsimp only
    linarith only [hu,hv,hh]
  positivity

theorem next_sep (r : Rides n m) (i : Fin m) :
    C.sep r ((Seats.previous i).val+1) ≤ C.sep r (i.val+1) + 2*g.tube := by
  have hd : Nat.dist ((Seats.previous i).val+1) (i.val+1) ≤ 1 := by
    simp only [Nat.dist,Seats.previous]
    omega
  have he := (C.left r.1).sep_lip (C.right r.2)
    (by omega : (Seats.previous i).val+1 ≤ m+1) (by omega : i.val+1 ≤ m+1)
  have ht := g.tube_large
  refine he.trans (add_le_add_right ?_ _)
  exact mul_le_of_le_one_right (by positivity) (by exact_mod_cast hd)

end Corridor

end CoulombBEC
