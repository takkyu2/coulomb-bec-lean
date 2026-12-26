module

public import CoulombBEC.GridForm
public import CoulombBEC.PointSample

/-!
# Paying for charge weights of many cells with one localization of the common test
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {b : Box} {ψ : Amp b.N} {F U : FieldFn b.N}
    {dU : Axis b.N → FieldFn b.N}

abbrev Grid (ℓ : ℝ) := CubeIndex (gridSize ℓ)
def gridCharge (ℓ : ℝ) (s : Finset (Grid ℓ)) :=
  weightedCount (N := N) ℓ (cellSet ℓ) (gridLaw ℓ gridUnit s gridCenter)

theorem grid_charge_add (hl : 1 ≤ ℓ) (s : Finset (Grid ℓ)) (X : Torus N) :
    ∑ j ∈ s, gridCharge ℓ {j} X ≤ gridCharge ℓ s X := by
  unfold gridCharge weightedCount
  rw [sum_comm]
  refine sum_le_sum fun i _ ↦ ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (chargePlus_nn (by linarith) _ _)
  change ∑ j ∈ s, ‖gridAmp ℓ gridUnit {j} gridCenter i X‖^2 ≤
    ‖gridAmp ℓ gridUnit s gridCenter i X‖^2
  simp only [grid_norm ℓ gridUnit_pos.le,sum_singleton,mul_pow,← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  simp only [sq]
  rw [sum_mul]
  exact sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (single_le_sum
    (f := fun k ↦ pairAmp ℓ i X (gridCenter k)) (fun k _ ↦ pairAmp_nn _ _ _ _) hj)
    (pairAmp_nn _ _ _ _)

theorem Ground.grid_charge (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hF : RealWave F ψ) (s : Finset (Grid b.side)) (hu : Observable b.side U dU) :
    expect F (fun X ↦ gridCharge b.side s X * ‖U X‖^2) ≤
      8 * b.N * (expect F (jetEnergy dU) + 4 * cellTax *
        expect F (fun X ↦ gridCount b.side s X * ‖U X‖^2)) := by
  let V := gridAmp b.side gridUnit s gridCenter (N := b.N)
  let W := gridJet b.side gridUnit s gridCenter (N := b.N)
  let P := CoulombBEC.pressure b.side (N := b.N)
  let H := picked (8*b.N) (4*cellSlope) P V
  have ho (i) : Observable b.side (V i) (W i) := trig_observable _ _ _ _
  have hr (i X) : conj (V i X) = V i X := by simp only [V,grid_formula,Complex.conj_ofReal]
  have hg (i X) : 4 * jetEnergy (W i) X ≤ 4*cellSlope * ‖V i X‖^2 := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (grid_grad hl gridUnit_pos.le s gridCenter i X)
      (by norm_num)
  have hh := pick_finset hF.lp (continuous_pressure b.side_pos) (by positivity : (0:ℝ) ≤ 8*b.N)
    ho hr (grid_amp_le hl s) hg (h.pressure hl hF) univ ∅ (disjoint_empty_right _) hu
  simp only [sum_empty,zero_add] at hh
  have he (i) (_ : i ∈ univ) : Continuous (H i) :=
    pick_cont (continuous_pressure b.side_pos) ho _ _ _
  have h1 : Continuous (fun X ↦ gridCharge b.side s X * ‖U X‖^2) :=
    (weighted_cont b.side_pos _ _).mul (hu.cont.1.norm.pow _)
  have h2 : Continuous (fun X ↦ 8*b.N * (4*cellTax) *
      (gridCount b.side s X * ‖U X‖^2)) :=
    continuous_const.mul ((count_cont _ _).mul (hu.cont.1.norm.pow _))
  rw [mul_add,← mul_assoc (8*b.N:ℝ),← sub_le_iff_le_add,← expect_scale F (8*b.N*(4*cellTax)),
    ← expect_sub hF.lp h1 h2]
  refine (expect_mono hF.lp (h1.sub h2) ?_ ?_).trans hh
  · exact (continuous_finsetSum _ he).mul (hu.cont.1.norm.pow _)
  intro X
  rw [Pi.sub_apply,← mul_assoc _ (gridCount b.side s X),← sub_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  unfold gridCharge weightedCount gridCount softCount
  rw [mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  simp only [chargePlus,picked,CoulombBEC.pressure,tagCost,V,gridAmp]
  have hq := short_volume b hl hd
  have ht := grid_tax
  unfold crowdTax at ht
  linear_combination ‖trigSum (cellSet b.side) (kick i)
    (gridLaw b.side gridUnit s gridCenter) X‖^2 * hq +
    8 * b.N * ‖trigSum (cellSet b.side) (kick i)
      (gridLaw b.side gridUnit s gridCenter) X‖^2 * ht

end CoulombBEC
