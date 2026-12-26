module

public import CoulombBEC.GridSlope
public import CoulombBEC.GridSample
public import CoulombBEC.RealCount
public import CoulombBEC.HighCount

/-!
# A single count estimate for arbitrarily many simultaneous localizations
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {b : Box} {ψ : Amp b.N} {F U : FieldFn b.N}
    {dU : Axis b.N → FieldFn b.N}

def gridCount (ℓ : ℝ) (s : Finset (CubeIndex (gridSize ℓ))) :=
  softCount (N := N) (cellSet ℓ) (gridLaw ℓ gridUnit s gridCenter)

def gridScale (d : ℝ) (k : ℕ) := 4 * d * (k + 1 : ℝ)

theorem grid_scale_large {d : ℝ} (hd : 1 ≤ d) (k : ℕ) : 1 ≤ gridScale d k := by
  unfold gridScale
  exact one_le_mul_of_one_le_of_one_le (by linarith) (by simp)

theorem grid_tax : crowdTax (4 * cellSlope) ≤ 4 * cellTax := by
  have := shellConstant_pos
  have hp : 0 ≤ packetCost := by unfold packetCost; positivity
  unfold cellTax crowdTax
  linarith

theorem Ground.grid_form (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hF : RealWave F ψ) (s : Finset (CubeIndex (gridSize b.side))) (hu : Observable b.side U dU) :
    expect F (fun X ↦ gridCount b.side s X ^ 2 * ‖U X‖^2) ≤
      cellScale * gridScale b.density s.card * (expect F (jetEnergy dU) +
        cellTax * expect F (fun X ↦ gridCount b.side s X * ‖U X‖^2)) := by
  have he := h.real_count hl hd hF hu (s := cellSet b.side)
    (c := gridLaw b.side gridUnit s gridCenter) (D := 4*cellSlope)
    (fun i X ↦ by rw [← gridAmp,grid_formula,Complex.conj_ofReal]) (grid_amp_le hl s)
    (fun i X ↦ by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (grid_grad hl gridUnit_pos.le s gridCenter i X)
        (by norm_num))
  let A := expect F (jetEnergy dU)
  let B := expect F (fun X ↦ gridCount b.side s X * ‖U X‖^2)
  have ha : 0 ≤ A := expect_nonneg _ fun _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hb : 0 ≤ B := expect_nonneg _ fun _ ↦ mul_nonneg (count_nn _ _ _) (sq_nonneg _)
  have hk : A + crowdTax (4*cellSlope) * B ≤ 4 * (A + cellTax * B) := by
    linarith [mul_le_mul_of_nonneg_right grid_tax hb]
  have hw : 32 * b.N * sampleCost b.side (cellSet b.side) (gridLaw b.side gridUnit s gridCenter)
      ≤ cellScale * b.density * (s.card+1 : ℝ) := by
    refine (mul_le_mul_of_nonneg_left (grid_cost hl s) (by positivity : (0:ℝ) ≤ 32*b.N)).trans ?_
    have hq := mul_nonneg cell_constants.1 (zero_le_one.trans hd)
    unfold cellScale Box.density Box.volume at *
    linear_combination hq
  refine he.trans ((mul_le_mul_of_nonneg_left hk
    (mul_nonneg (by positivity) (sampleCost_nn _ _ _))).trans ?_)
  exact (mul_le_mul_of_nonneg_right hw (mul_nonneg (by norm_num : (0:ℝ) ≤ 4)
    (add_nonneg ha (mul_nonneg cell_constants.2.1 hb)))).trans_eq
      (by change _ = _ * (A + cellTax * B); unfold gridScale; ring)

end CoulombBEC
