module

public import CoulombBEC.GridCharge

/-!
# Absorbing the linear localized count against its full square
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {ψ : Amp b.N} {F U : FieldFn b.N} {dU : Axis b.N → FieldFn b.N}

theorem cellScale_pos : 0 < cellScale := by unfold cellScale cubeEnergy; positivity

theorem first_absorb {J W B t a : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (hw : 0 ≤ W)
    (hy : 2 * (a * (t+1)) * W ≤ a * (J + t * W) + (a * (t+1))^2 * B) :
    W ≤ J + a * (t+1)^2 * B := by
  apply (mul_le_mul_iff_right₀ ha).mp
  linear_combination hy + mul_nonneg (mul_nonneg ha.le (add_nonneg ht zero_le_one)) hw

theorem Ground.grid_first (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hF : RealWave F ψ) (s : Finset (Grid b.side)) (hu : Observable b.side U dU) :
    expect F (fun X ↦ gridCount b.side s X * ‖U X‖^2) ≤ expect F (jetEnergy dU) +
      (cellScale * gridScale b.density s.card) * (cellTax+1)^2 *
        expect F (fun X ↦ ‖U X‖^2) := by
  let A := cellScale * gridScale b.density s.card
  let L := A * (cellTax+1)
  let n := gridCount (N := b.N) b.side s
  have ha : 0 < A := mul_pos cellScale_pos (zero_lt_one.trans_le (grid_scale_large hd _))
  have hc : Continuous n := count_cont _ _
  have hw : Continuous (fun X ↦ ‖U X‖^2) := hu.cont.1.norm.pow _
  have h1 : Continuous (fun X ↦ 2*L * (n X * ‖U X‖^2)) := continuous_const.mul (hc.mul hw)
  have h2 : Continuous (fun X ↦ n X ^ 2 * ‖U X‖^2) := (hc.pow _).mul hw
  have h3 : Continuous (fun X ↦ L^2 * ‖U X‖^2) := continuous_const.mul hw
  refine first_absorb ha cell_constants.2.1 (expect_nonneg _ fun X ↦
    mul_nonneg (count_nn _ _ _) (sq_nonneg _)) ?_
  have he : expect F (fun X ↦ 2*L * (n X * ‖U X‖^2)) ≤
      expect F (fun X ↦ n X ^ 2 * ‖U X‖^2 + L^2 * ‖U X‖^2) := by
    refine expect_mono hF.lp h1 (h2.add h3) fun X ↦ ?_
    linear_combination mul_nonneg (sq_nonneg (n X - L)) (sq_nonneg ‖U X‖)
  rw [expect_scale,expect_add hF.lp h2 h3,expect_scale F (L^2)] at he
  exact he.trans (add_le_add_left (h.grid_form hl hd hF s hu) _)

end CoulombBEC
