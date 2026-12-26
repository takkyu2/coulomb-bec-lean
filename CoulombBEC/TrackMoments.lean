module

public import CoulombBEC.LocalExpense
public import CoulombBEC.DriftTotal

/-!
# Conditional averages at a fixed terminal configuration
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {b : Box} {τ E : ℝ}

namespace PathGrid

variable (j : PathGrid b τ)

def conditional (E : ℝ) (z : j.Point) (H : j.Tracks → ℝ) :=
  (𝔼 x, j.row E z x * H x) / j.atEnd E z

def charge (E : ℝ) (ζ : j.Track → ℝ) (z : j.Point) (i : Fin b.N) :=
  j.expense E ζ z i / j.atEnd E z

namespace Valid

variable {j : PathGrid b τ} (h : j.Valid E) (hτ : 0 < τ)

include h hτ

theorem end_pos (z : j.Point) : 0 < j.atEnd E z := by
  rw [atEnd,expect_eq_sum_div_card]
  exact div_pos (sum_pos (fun x _ ↦ h.row_pos hτ z x) univ_nonempty)
    (by simp; positivity)

theorem charge_nn (ζ : j.Track → ℝ) (z : j.Point) (i : Fin b.N) :
    0 ≤ j.charge E ζ z i :=
  div_nonneg (driftCost_nn (h.row_pos hτ z) ζ i) (h.end_pos hτ z).le

theorem single_error (ζ : j.Track → ℝ) (z : j.Point) (i : Fin b.N) :
    (j.conditional E z (fun x ↦ ζ (x i)))^2 ≤ j.charge E ζ z i := by
  have hp := h.end_pos hτ z
  rw [conditional,charge,div_pow,div_le_div_iff₀ (by positivity) hp,sq (j.atEnd E z),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hp.le
  rw [mul_comm (j.expense _ _ _ _)]
  exact drift_single (h.row_pos hτ z) ζ i

theorem double_error {ζ : j.Track → ℝ} (hz : ∀ a, |ζ a| ≤ 1) (z : j.Point)
    {i k : Fin b.N} (hik : i ≠ k) :
    (j.conditional E z (fun x ↦ ζ (x i)*ζ (x k)))^2 ≤
      j.charge E ζ z i + j.charge E ζ z k := by
  have hp := h.end_pos hτ z
  rw [conditional,charge,charge,← add_div,div_pow,div_le_div_iff₀ (by positivity) hp,
    sq (j.atEnd E z),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hp.le
  rw [mul_comm _ (j.atEnd E z)]
  exact drift_double (h.row_pos hτ z) hz hik

theorem combined_error {ζ : j.Track → ℝ} (hz : ∀ a, |ζ a| ≤ 1) (z : j.Point)
    (s : Finset (Fin b.N)) :
    j.conditional E z (fun x ↦ (∑ i ∈ s, ζ (x i))^2) ≤
      (s.card:ℝ) * (8 + 2 * ∑ i ∈ s, j.charge E ζ z i) := by
  have hp := h.end_pos hτ z
  rw [conditional,div_le_iff₀ hp,mul_assoc,add_mul,mul_assoc,Finset.sum_mul]
  simp_rw [charge,div_mul_cancel₀ _ hp.ne']
  exact drift_total_sq (h.row_pos hτ z) hz s

end Valid

end PathGrid

end CoulombBEC
