module

public import CoulombBEC.NormalizedMoves
public import CoulombBEC.RoofMoment

/-!
# The off-diagonal short-tag expectation at fixed terminal configuration
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ E : ℝ} {j : PathGrid b τ} {F : FieldFn b.N}

open Turn

def tagCost (j : PathGrid b τ) (E : ℝ) : Tags b.N j.Vertex := j.charge E j.centeredTag

theorem conditional_eq (j : PathGrid b τ) (E : ℝ) (Y : j.Point) (G : j.Tracks → ℝ) :
    j.conditional E Y G = assess (fun x ↦ j.row E Y x / j.atEnd E Y) G := by
  simp only [conditional,assess,expect_eq_sum_div_card,div_mul_eq_mul_div,← sum_div]
  ring

theorem tagCost_le (hv : j.Valid E) (hτ : 0 < τ) (Y : j.Point) (i : Fin b.N) :
    j.tagCost E Y i ≤ 1 := by
  apply (div_le_one (hv.end_pos hτ Y)).mpr
  apply expect_le_expect
  intro x _
  apply mul_le_of_le_one_right (hv.row_pos hτ Y x).le
  simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _)
    (trackDrift_bound (hv.row_pos hτ Y) (j.centered_bound hτ) i x) 2

variable {R : j.Point → Prop} {S : j.Vertex → Prop} {U M : ℝ} {u v : j.Vertex → ℝ}

theorem tagged_table (hv : j.Valid E) (hτ : 0 < τ) (hb : ShortBudget j E)
    (hc : Cover R u S U M) (hu : ∀ x, 0 ≤ u x) (Y : j.Point) (hy : R Y) :
    table u (j.labelPair E) Y ≤ M*(8*(U/b.N) + 2*tab (roof S U) (j.tagCost E) Y) := by
  exact hc.weighted hu (fun x ↦ div_nonneg (hv.row_pos hτ Y x).le (hv.end_pos hτ Y).le)
    (fun x i ↦ j.centeredTag (x i)) (fun Z ↦ (hb.2.2.2 Z).2.1) Y hy
    (fun _ _ ↦ j.conditional_eq ..) (fun t ↦ by
      rw [← conditional_eq]
      exact (hb.2.2.2 Y).2.2.2.2 t)

end PathGrid

end CoulombBEC
