module

public import CoulombBEC.GridSquares
public import CoulombBEC.GridCrowding

/-!
# A quadratic form bound for actual particle counts in any collection of grid balls
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {b : Box} {ψ : Amp b.N} {F U : FieldFn b.N}
    {dU : Axis b.N → FieldFn b.N}

def ballSquares (ℓ : ℝ) (s : Finset (Grid ℓ)) (X : Torus N) :=
  ∑ j ∈ s, ballCount ℓ (gridCenter j) X ^ 2

def ballFactor := (4 / gridUnit^2)^2
def ballSquaresCost := ballFactor * squaresCost

theorem ballFactor_pos : 0 < ballFactor := by
  have := gridUnit_pos
  unfold ballFactor
  positivity

theorem ballSquaresCost_pos : 0 < ballSquaresCost := mul_pos ballFactor_pos squaresCost_pos

theorem ballSquares_le (hl : 1 ≤ ℓ) (s : Finset (Grid ℓ)) (X : Torus N) :
    ballSquares ℓ s X ≤ ballFactor * gridSquares ℓ s X := by
  unfold ballSquares ballFactor gridSquares
  rw [mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  rw [← mul_pow]
  refine pow_le_pow_left₀ (ball_count_nn _ _ _) ?_ _
  rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos gridUnit_pos _),mul_comm _ (gridUnit^2)]
  simpa [gridHits] using grid_hits_bound hl {j} X

theorem measurable_ballSquares (ℓ : ℝ) (s : Finset (Grid ℓ)) :
    Measurable (ballSquares (N := N) ℓ s) :=
  Finset.measurable_fun_sum s fun j _ ↦ (ball_count_meas ℓ (gridCenter j)).pow_const _

theorem ballSquares_int (hl : 1 ≤ b.side) (hF : MemLp F 2 volume)
    (s : Finset (Grid b.side)) (hc : Continuous U) :
    Integrable (fun X ↦ ballSquares b.side s X * ‖U X‖^2 * ‖F X‖^2) ∧
    expect F (fun X ↦ ballSquares b.side s X * ‖U X‖^2) ≤
      ballFactor * expect F (fun X ↦ gridSquares b.side s X * ‖U X‖^2) := by
  have hq : Continuous (fun X : Torus b.N ↦ ballFactor * (gridSquares b.side s X * ‖U X‖^2)) :=
    continuous_const.mul ((continuous_finsetSum _ (fun _ _ ↦ (count_cont _ _).pow _)).mul
      (hc.norm.pow _))
  have hi := expect_int hF hq
  have hj (X) : 0 ≤ ballSquares b.side s X * ‖U X‖^2 * ‖F X‖^2 :=
    mul_nonneg (mul_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have hh (X) : ballSquares b.side s X * ‖U X‖^2 * ‖F X‖^2 ≤
      ballFactor * (gridSquares b.side s X * ‖U X‖^2) * ‖F X‖^2 := by
    rw [← mul_assoc ballFactor]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (ballSquares_le hl s X) (sq_nonneg _)) (sq_nonneg _)
  have ht : Integrable (fun X ↦ ballSquares b.side s X * ‖U X‖^2 * ‖F X‖^2) :=
    hi.mono' (((measurable_ballSquares b.side s).mul (hc.norm.pow _).measurable
      ).aestronglyMeasurable.mul (normSq_int hF).aestronglyMeasurable)
      (ae_of_all _ fun X ↦ by rw [Real.norm_of_nonneg (hj X)]; exact hh X)
  rw [← expect_scale F ballFactor]
  exact ⟨ht,integral_mono ht hi hh⟩

theorem Ground.ball_squares (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hF : RealWave F ψ) (s : Finset (Grid b.side)) (hu : Observable b.side U dU) :
    expect F (fun X ↦ ballSquares b.side s X * ‖U X‖^2) ≤
    ballSquaresCost * b.density * (expect F (jetEnergy dU) +
      b.density * s.card * expect F (fun X ↦ ‖U X‖^2)) := by
  refine (ballSquares_int hl hF.lp s hu.cont.1).2.trans ?_
  refine (mul_le_mul_of_nonneg_left (h.grid_squares_bound hl hd hF s hu)
    ballFactor_pos.le).trans_eq ?_
  unfold ballSquaresCost
  ring

end CoulombBEC
