module

public import CoulombBEC.GridFirst

/-!
# The sum of all local count squares costs a single kinetic term
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {ψ : Amp b.N} {F U : FieldFn b.N} {dU : Axis b.N → FieldFn b.N}

def gridSquares {N : ℕ} (ℓ : ℝ) (s : Finset (Grid ℓ)) (X : Torus N) :=
  ∑ j ∈ s, gridCount ℓ {j} X^2

theorem Ground.grid_squares (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hF : RealWave F ψ) (s : Finset (Grid b.side)) (hu : Observable b.side U dU) :
    expect F (fun X ↦ gridSquares b.side s X * ‖U X‖^2) ≤
    cellScale * b.density * (expect F (jetEnergy dU) +
      4 * cellTax * expect F (fun X ↦ gridCount b.side s X * ‖U X‖^2)) := by
  let C := 4 * ((1+cubeEnergy)^2 * (8/b.side^3))
  have hp : 0 ≤ C := by have := b.side_pos; unfold C cubeEnergy; positivity
  let L (j : Grid b.side) (X : Torus b.N) := gridCount b.side {j} X^2 * ‖U X‖^2
  let R (j : Grid b.side) (X : Torus b.N) := gridCharge b.side {j} X * ‖U X‖^2
  have hL (j) (_ : j ∈ s) : Continuous (L j) :=
    ((count_cont _ _).pow _).mul (hu.cont.1.norm.pow _)
  have hR (j) (_ : j ∈ s) : Continuous (R j) :=
    (weighted_cont b.side_pos _ _).mul (hu.cont.1.norm.pow _)
  have he (j : Grid b.side) : expect F (L j) ≤ C * expect F (R j) := by
    refine (weighted_square b.side_pos h.1 hF hu (cellSet b.side)
      (gridLaw b.side gridUnit {j} gridCenter)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (expect_nonneg _ fun X ↦
      mul_nonneg (weighted_nn b.side_pos _ _ X) (sq_nonneg _))
    exact mul_le_mul_of_nonneg_left (by simpa using grid_cost hl {j}) (by norm_num)
  have hj : ∑ j ∈ s, expect F (R j) ≤
      expect F (fun X ↦ gridCharge b.side s X * ‖U X‖^2) := by
    rw [← expect_sum hF.lp s hR]
    refine expect_mono hF.lp (continuous_finsetSum _ hR)
      ((weighted_cont b.side_pos _ _).mul (hu.cont.1.norm.pow _)) fun X ↦ ?_
    simp only [R,← sum_mul]
    exact mul_le_mul_of_nonneg_right (grid_charge_add hl s X) (sq_nonneg _)
  simp only [gridSquares,sum_mul]
  rw [expect_sum hF.lp s hL]
  refine (sum_le_sum fun j _ ↦ he j).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (hj.trans (h.grid_charge hl hd hF s hu)) hp).trans_eq ?_
  unfold C cellScale Box.density Box.volume
  ring

def squaresCost := cellScale * (1 + 4 * cellTax) +
  32 * cellTax * cellScale^2 * (cellTax+1)^2

theorem squaresCost_pos : 0 < squaresCost := by
  have := cellScale_pos
  have := cell_constants.2.1
  unfold squaresCost
  positivity

theorem Ground.grid_squares_bound (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hF : RealWave F ψ) (s : Finset (Grid b.side)) (hu : Observable b.side U dU) :
    expect F (fun X ↦ gridSquares b.side s X * ‖U X‖^2) ≤
    squaresCost * b.density * (expect F (jetEnergy dU) +
      b.density * s.card * expect F (fun X ↦ ‖U X‖^2)) := by
  have hs := cellScale_pos
  have ht := cell_constants.2.1
  have hp := zero_lt_one.trans_le hd
  have hJ : 0 ≤ expect F (jetEnergy dU) := expect_nonneg _ fun _ ↦
    sum_nonneg fun _ _ ↦ sq_nonneg _
  have hM : 0 ≤ expect F (fun X ↦ ‖U X‖^2) := expect_nonneg _ fun _ ↦ sq_nonneg _
  rcases s.eq_empty_or_nonempty with rfl|he
  · simp only [gridSquares,sum_empty,zero_mul,expect_const,card_empty,Nat.cast_zero,
      mul_zero,add_zero]
    exact mul_nonneg (mul_nonneg squaresCost_pos.le hp.le) hJ
  have hk : (s.card:ℝ) + 1 ≤ 2 * s.card := by
    have : (1:ℝ) ≤ s.card := by exact_mod_cast he.card_pos
    linarith
  refine (h.grid_squares hl hd hF s hu).trans ?_
  have ha := h.grid_first hl hd hF s hu
  unfold gridScale at ha
  unfold squaresCost
  linear_combination 4 * cellScale * b.density * cellTax * ha +
    16 * cellTax * cellScale^2 * (cellTax+1)^2 * b.density^2 *
      expect F (fun X ↦ ‖U X‖^2) * hk +
    32 * cellTax * cellScale^2 * (cellTax+1)^2 * b.density * hJ +
    cellScale * (1 + 4 * cellTax) * b.density^2 * s.card * hM

end CoulombBEC
