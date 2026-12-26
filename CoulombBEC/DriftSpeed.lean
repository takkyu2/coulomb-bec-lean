module

public import CoulombBEC.TransverseArea

/-!
# Integer velocities under rounding and reversal
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace Sway

variable {n w m : ℕ} [NeZero n]

theorem drift_step (Y : Draw w) {i : ℕ} (hi : i ≤ w) (a : Fin 2) :
    axisGap (drift n Y i a) (drift n Y (i+1) a) ≤ 1 := by
  apply (axisGap.integer _ _).trans
  obtain ⟨h₁,h₂⟩ := abs_le.mp (offset_step Y hi a)
  have h := Int.floor_mono (show offsetAt Y i a ≤ offsetAt Y (i+1) a + 1 by linarith)
  have h' := Int.floor_mono (show offsetAt Y (i+1) a ≤ offsetAt Y i a + 1 by linarith)
  rw [Int.floor_add_one] at h h'
  omega

def time (m i : ℕ) := min i (m+1-i)

theorem time_step (Y : Draw (m+1)) {i : ℕ} (hi : i ≤ m) (a : Fin 2) :
    axisGap (drift n Y (time m i) a) (drift n Y (time m (i+1)) a) ≤ 1 := by
  unfold time
  have hd : ∀ t ≤ m+1, axisGap (drift n Y t a) (drift n Y (t+1) a) ≤ 1 :=
    fun _ h ↦ drift_step Y h a
  rcases lt_trichotomy i (m-i) with h | h | h
  · rw [min_eq_left (by omega),min_eq_left (by omega)]
    exact hd _ (by omega)
  · rw [show min i (m+1-i) = min (i+1) (m+1-(i+1)) by omega,axisGap.zero]
    omega
  rw [min_eq_right (by omega),min_eq_right (by omega),axisGap.symm,
    show m+1-i=m+1-(i+1)+1 by omega]
  exact hd _ (by omega)

end Sway

end CoulombBEC
