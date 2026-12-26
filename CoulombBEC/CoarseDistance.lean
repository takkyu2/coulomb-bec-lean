module

public import CoulombBEC.ObstacleComparison

/-!
# Distances in integer units on a periodic axis, with the exact physical scale
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

variable {n : ℕ}

def axisGap (a c : ZMod n) : ℕ := (a-c).valMinAbs.natAbs

namespace axisGap

variable {a c d : ZMod n}

theorem zero (a : ZMod n) : axisGap a a = 0 := by simp [axisGap]

theorem eq_zero : axisGap a c = 0 ↔ a = c := by
  rw [axisGap,Int.natAbs_eq_zero,ZMod.valMinAbs_eq_zero,sub_eq_zero]

theorem one (h : a ≠ c) : 1 ≤ axisGap a c :=
  Nat.one_le_iff_ne_zero.mpr (mt eq_zero.mp h)

theorem symm (a c : ZMod n) : axisGap a c = axisGap c a := by
  rw [axisGap,axisGap,← ZMod.natAbs_valMinAbs_neg (a-c),neg_sub]

theorem triangle (a c d : ZMod n) : axisGap a c ≤ axisGap a d + axisGap d c := by
  have h := (ZMod.natAbs_valMinAbs_add_le (a-d) (d-c)).trans (Int.natAbs_add_le ..)
  rw [sub_add_sub_cancel] at h
  exact h

theorem shift (a c d : ZMod n) : axisGap (a+d) (c+d) = axisGap a c := by
  rw [axisGap,axisGap,add_sub_add_right_eq_sub]

theorem add (a c d e : ZMod n) :
    axisGap (a+d) (c+e) ≤ axisGap a c + axisGap d e := by
  refine (triangle _ _ (c+d)).trans_eq ?_
  rw [shift,add_comm c d,add_comm c e,shift]

theorem positive {k : ℕ} (hk : k ≤ n/2) : axisGap (k : ZMod n) 0 = k := by
  rw [axisGap,sub_zero,ZMod.valMinAbs_natCast_of_le_half hk,Int.natAbs_natCast]

theorem segment {i k : ℕ} (hi : i ≤ k) (hk : k ≤ n/2) :
    axisGap (k:ZMod n) i = k-i := by
  rw [axisGap,← Nat.cast_sub hi,ZMod.valMinAbs_natCast_of_le_half (by omega),Int.natAbs_natCast]

theorem near_iff {r : ℕ} [NeZero n] : Roof.Near r a c ↔ axisGap a c ≤ r := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    rw [symm,axisGap,add_sub_cancel_left]
    rw [Int.abs_eq_natAbs] at hz
    have h : z.natAbs ≤ r := by exact_mod_cast hz
    refine le_trans ?_ h
    rcases z.natAbs_eq with h|h
    · rw [h,Int.cast_natCast,ZMod.valMinAbs_natAbs_eq_min,ZMod.val_natCast]
      exact (min_le_left ..).trans (Nat.mod_le ..)
    rw [h,Int.cast_neg,Int.cast_natCast,ZMod.natAbs_valMinAbs_neg,
      ZMod.valMinAbs_natAbs_eq_min,ZMod.val_natCast,Int.natAbs_neg,Int.natAbs_natCast]
    exact (min_le_left ..).trans (Nat.mod_le ..)
  intro h
  rw [symm,axisGap] at h
  refine ⟨(c-a).valMinAbs,by rw [Int.abs_eq_natAbs]; exact_mod_cast h,?_⟩
  rw [ZMod.coe_valMinAbs,add_sub_cancel]

theorem integer [NeZero n] (z v : ℤ) : axisGap (z:ZMod n) v ≤ (z-v).natAbs :=
  near_iff.mp ⟨v-z,by rw [Int.abs_eq_natAbs,← Int.natAbs_neg (v-z),neg_sub],by
    rw [Int.cast_sub,add_sub_cancel]⟩

theorem physical [NeZero n] (a c : ZMod n) :
    ‖ZMod.toAddCircle a - ZMod.toAddCircle c‖ = (axisGap a c:ℝ) / n := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  let z := (a-c).valMinAbs
  have he : |(z:ℝ)| = (axisGap a c:ℝ) := by
    rw [← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
    rfl
  have hs : (axisGap a c:ℝ) ≤ n/2 :=
    (Nat.cast_le.mpr (ZMod.natAbs_valMinAbs_le (a-c))).trans Nat.cast_div_le
  rw [← map_sub,show ZMod.toAddCircle (a-c) =
    (((z:ℝ)/n:ℝ) : UnitAddCircle) by rw [← ZMod.toAddCircle_intCast,show (z:ZMod n) =
      a-c from ZMod.coe_valMinAbs _], (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr,
    abs_div,he,abs_of_pos hn]
  rw [abs_div,he,abs_of_pos hn,abs_one,div_le_iff₀ hn]
  linarith

end axisGap

end CoulombBEC
