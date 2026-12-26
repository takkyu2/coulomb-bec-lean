module

public import CoulombBEC.RecordCeiling

/-!
# The coarse grid is fixed while the microscopic mesh is removed
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Corridor

open Roof

variable {n m : ℕ} [NeZero n] {g : Gate} {b : Box} {τ : ℝ} {j : PathGrid b τ}
  (C : Corridor g b n m)

variable [NeZero m]

def recordLimit (τ : ℝ) (U : Finset (Node n)) :=
  ∑ z ∈ Pair.marks U, ∑ H ∈ (C.zone U).powerset,
    C.markLimit τ U z * (g.selectionCap^2*g.inverse b)^H.card

def meshLimit (τ : ℝ) :=
  C.recordLimit τ ∅ + ∑ U ∈ nonemptyRecords C.risk (n/2), C.recordLimit τ U

theorem overrun_ceiling (hg : g.Calibrated b τ n) (same : Prop) (p : j.Path) :
    C.overrun same p ≤ C.meshLimit τ := by
  have hh (U) : C.remainder same U p ≤ C.recordLimit τ U := by
    have := g.inverse_pos b
    exact sum_le_sum fun z _ ↦ sum_le_sum fun H _ ↦
      mul_le_mul_of_nonneg_right (C.mark_le hg p same U z H) (by positivity)
  exact add_le_add (hh ∅) (sum_le_sum fun U _ ↦
    (mul_le_of_le_one_left (C.remainder_nn same hg.time U p) (flag_le _)).trans (hh U))

omit [NeZero m] in
theorem residual_pos (τ : ℝ) (same : Prop) : 0 < C.residual τ same := by
  have := pref_pos g τ
  have := C.size_pos τ
  have := flag_nn same
  unfold residual
  positivity

end Corridor

end CoulombBEC
