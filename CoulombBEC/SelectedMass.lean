module

public import CoulombBEC.SoftPressure
public import CoulombBEC.SampleTotal

/-!
# Absorbing the exact cost of selecting an arbitrary number of labels
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {ψ : Amp b.N} {F U : FieldFn b.N} {dU : Axis b.N → FieldFn b.N}
    {s : Finset Wave} {c : Wave → ℝ} {v : Fin b.N → Amp b.N} {D : ℝ}

theorem selection_charge (hl : 0 < b.side) (hv : ∀ i, Domain b.side (v i))
    (hw : ∀ i, RealWave (fun X ↦ trigSum s (kick i) c X * (U X * F X)) (v i)) (i : Fin b.N) :
    sampledCharge b.side i (v i) =
      expect F (fun X ↦ chargeValue b.side i X * ‖trigSum s (kick i) c X‖^2 * ‖U X‖^2) ∧
    mass (v i) = expect F (fun X ↦ ‖trigSum s (kick i) c X‖^2 * ‖U X‖^2) := by
  rw [← (hw i).charge_expect hl (hv i),← (hw i).norm_mul]
  simp [expect,mul_pow,mul_assoc]

theorem Ground.selected_charge (h : Ground b ψ) (hl : 1 ≤ b.side) (hF : RealWave F ψ)
    (hu : Observable b.side U dU)
    (hb : ∀ i : Fin b.N, PacketCentered b.side s (kick i) c)
    (hD : ∀ (i : Fin b.N) X, selectionEnergy b.side s (kick i) c X ≤
      D * ‖trigSum s (kick i) c X‖^2)
    (hv : ∀ i, Domain b.side (v i))
    (hw : ∀ i, RealWave (fun X ↦ trigSum s (kick i) c X * (U X * F X)) (v i)) :
    ∑ i, sampledCharge b.side i (v i) ≤ 8*b.N * expect F (jetEnergy dU) +
      (tagCost b.N + 8*b.N*D) * ∑ i, mass (v i) := by
  let T := tagCost b.N + 8*b.N*D
  let H := selectAt b.side (8*b.N) (CoulombBEC.pressure b.side)
    s (fun i : Fin b.N ↦ kick i) c
  have hc (i : Fin b.N) : Continuous (fun X ↦ H i X * ‖U X‖^2) :=
    (select_cont (continuous_pressure b.side_pos) _ _ _ _ _ _).mul (hu.cont.1.norm.pow _)
  have he (i : Fin b.N) : sampledCharge b.side i (v i) - T * mass (v i) ≤
      expect F (fun X ↦ H i X * ‖U X‖^2) := by
    let K := trigSum s (kick i) c
    have hk : Continuous K := (trig_observable b.side s (kick i) c).cont.1
    have hL : Continuous (fun X ↦ chargeValue b.side i X * ‖K X‖^2 * ‖U X‖^2) :=
      ((continuous_chargeValue b.side_pos _).mul (hk.norm.pow _)).mul (hu.cont.1.norm.pow _)
    have hR : Continuous (fun X ↦ T * (‖K X‖^2 * ‖U X‖^2)) :=
      continuous_const.mul ((hk.norm.pow _).mul (hu.cont.1.norm.pow _))
    obtain ⟨ha,hb⟩ := selection_charge b.side_pos hv hw i
    rw [ha,hb,← expect_scale,← expect_sub hF.lp hL hR]
    refine expect_mono hF.lp (hL.sub hR) (hc i) (fun X ↦ ?_)
    simp only [K,T,H,selectAt,CoulombBEC.pressure]
    linear_combination (8*(b.N:ℝ)*‖U X‖^2) * hD i X
  have hh := h.soft_pressure hl hF hb hu
  simp only [sum_mul] at hh
  rw [expect_sum hF.lp _ (fun i _ ↦ hc i)] at hh
  rw [← sub_le_iff_le_add, mul_sum,← sum_sub_distrib]
  exact (sum_le_sum fun i _ ↦ he i).trans hh

end CoulombBEC
