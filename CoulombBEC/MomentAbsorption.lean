module

public import CoulombBEC.CellCount

/-!
# Pointwise absorption of the count weights in the high moment estimate
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

def cellThreshold := 1 + 2 * cellScale * (4*cellSlope + cellTax)
def momentLevel (d : ℝ) (n : ℕ) := cellThreshold * (d + (n:ℝ)+1)

theorem threshold_large : 1 ≤ cellThreshold := by
  obtain ⟨ha,hb,hc⟩ := cell_constants
  exact le_add_of_nonneg_right (by positivity)

theorem threshold_pos : 0 < cellThreshold := zero_lt_one.trans_le threshold_large

theorem momentLevel_pos {d : ℝ} (hd : 1 ≤ d) (n : ℕ) : 0 < momentLevel d n := by
  have := threshold_pos
  have := zero_lt_one.trans_le hd
  unfold momentLevel
  positivity

theorem cell_mono_high {d y : ℝ} {n : ℕ} (hd : 1 ≤ d) (hy : momentLevel d n ≤ y) :
    2 * cellScale * d * (((n:ℝ)+1)^2 * (4*cellSlope) * y^(2*n+1) +
      cellTax * y^(2*n+3)) ≤ y^(2*n+4) := by
  obtain ⟨ha,hb,hc⟩ := cell_constants
  have hn : 0 ≤ d := zero_le_one.trans hd
  have hy' := (momentLevel_pos hd n).le.trans hy
  have hny : (n:ℝ)+1 ≤ y :=
    le_trans (by linarith : (n:ℝ)+1 ≤ d+n+1) ((le_mul_of_one_le_left
      (by positivity) threshold_large).trans hy)
  have ht : 2*cellScale*(4*cellSlope+cellTax)*d ≤ y := by
    refine le_trans ?_ hy
    exact mul_le_mul (le_add_of_nonneg_left zero_le_one)
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) hn threshold_pos.le
  calc
    _ ≤ 2 * cellScale * d * (y^2 * (4*cellSlope) * y^(2*n+1) +
        cellTax * y^(2*n+3)) := by gcongr
    _ = 2 * cellScale * (4*cellSlope+cellTax) * d * y^(2*n+3) := by ring
    _ ≤ y * y^(2*n+3) := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = y^(2*n+4) := by ring

theorem cell_mono_all {d x : ℝ} (hd : 1 ≤ d) (hx : 0 ≤ x) (n : ℕ) :
    2 * (cellScale * d) * (((n:ℝ)+1)^2 * (4*cellSlope) * x^(2*n+1) +
      cellTax * x^(2*n+3)) ≤ x^(2*n+4) + momentLevel d n ^ (2*n+4) := by
  obtain ⟨ha,hb,hc⟩ := cell_constants
  have hn : 0 ≤ d := zero_le_one.trans hd
  have he := momentLevel_pos hd n
  rw [← mul_assoc 2]
  rcases le_total x (momentLevel d n) with h|h
  · refine le_trans ?_ ((cell_mono_high hd (le_refl (momentLevel d n))).trans
      (le_add_of_nonneg_left (by positivity : (0:ℝ) ≤ x^(2*n+4))))
    gcongr
  · exact (cell_mono_high hd h).trans (le_add_of_nonneg_right (by positivity))

end CoulombBEC
