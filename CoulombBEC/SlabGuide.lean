module

public import CoulombBEC.SlabFrame

/-!
# A deterministic route constant near either end
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace Sway

def towards (x y t : ℕ) := min (x+t) (max (x-t) y)

theorem towards_step {x y t s : ℕ} {n : ℕ} [NeZero n]
    (hl : t ≤ s+1) (hu : s ≤ t+1) :
    axisGap (towards x y t:ZMod n) (towards x y s) ≤ 1 := by
  rw [← Int.cast_natCast,← Int.cast_natCast (towards x y s)]
  apply (axisGap.integer _ _).trans
  unfold towards
  omega

namespace Frame

variable {n m k : ℕ} (P : Frame n m k)

def guide (z : Tickets k) (i : ℕ) : Floor n := fun a ↦
  towards (z.1 a).val ((z.2 a).val + P.delta a) (i - (m+1)/3)

theorem guide_start (z : Tickets k) {i : ℕ} (hi : i ≤ width k) :
    P.guide z i = base z.1 := by
  funext a
  unfold guide base
  have := P.broad
  congr 1
  unfold towards
  omega

theorem guide_end (z : Tickets k) {i : ℕ} (hi : m+1-i ≤ width k) :
    P.guide z i = P.tip z.2 := by
  funext a
  unfold guide tip
  rw [← Nat.cast_add]
  congr 1
  have := P.broad
  have := P.short a
  have := (z.1 a).isLt
  have := (z.2 a).isLt
  unfold towards
  omega

variable [NeZero n]

def lane (p : Pick m k) : Lane n m where
  trace i := P.guide p.1 i + drift n p.2 (time m i)
  size := P.size
  step i hi a := by
    apply (axisGap.add ..).trans
    have hs : axisGap (P.guide p.1 i a) (P.guide p.1 (i+1) a) ≤ 1 :=
      towards_step (by omega) (by omega)
    exact (Nat.add_le_add hs (time_step p.2 hi a)).trans (by decide)

theorem entry (p : Pick m k) : (P.lane p).entry = origin p.1.1 := by
  have ht : time m 0 = 0 := by simp [time]
  simp [Lane.entry,Lane.lifted,lane,ht,guide_start _ _ (Nat.zero_le _),origin,drift_zero]

theorem exit (p : Pick m k) : (P.lane p).exitCell = P.terminal p.1.2 := by
  have ht : time m (m+1) = 0 := by simp [time]
  simp [Lane.exitCell,Lane.lifted,lane,ht,
    guide_end _ _ (show m+1-(m+1) ≤ width k by omega),terminal,drift_zero]

end Frame

end Sway

end CoulombBEC
