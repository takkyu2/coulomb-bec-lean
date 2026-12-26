module

public import CoulombBEC.SelectReal
public import CoulombBEC.CountForm

/-!
# Form estimate for a sum of translated packets with arbitrary signs of Fourier coefficients
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {ψ : Amp b.N} {F U : FieldFn b.N} {dU : Axis b.N → FieldFn b.N}
    {s : Finset Wave} {c : Wave → ℝ} {D : ℝ}

theorem Ground.real_count (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hF : RealWave F ψ) (hu : Observable b.side U dU)
    (hr : ∀ (i : Fin b.N) X, conj (trigSum s (kick i) c X) = trigSum s (kick i) c X)
    (hs : ∀ (i : Fin b.N) X, ‖trigSum s (kick i) c X‖ ≤ 1/2)
    (hD : ∀ (i : Fin b.N) X, 4 * jetEnergy (packetJet b.side s (kick i) c) X ≤
      D * ‖trigSum s (kick i) c X‖^2) :
    expect F (fun X ↦ softCount s c X ^ 2 * ‖U X‖^2) ≤
      32 * b.N * sampleCost b.side s c * (expect F (jetEnergy dU) +
      crowdTax D * expect F (fun X ↦ softCount s c X * ‖U X‖^2)) := by
  refine h.count_via hl hd hF hu ?_
  intro v hv hw
  let V (i : Fin b.N) := trigSum s (kick i) c
  let T := tagCost b.N + 8*b.N*D
  let H := picked (8*b.N) D (CoulombBEC.pressure b.side) V
  have ho (i : Fin b.N) : Observable b.side (V i) (packetJet b.side s (kick i) c) :=
    trig_observable b.side s (kick i) c
  have hc (i : Fin b.N) : Continuous (fun X ↦ H i X * ‖U X‖^2) :=
    (pick_cont (continuous_pressure b.side_pos) ho _ _ _).mul (hu.cont.1.norm.pow _)
  have he (i : Fin b.N) : sampledCharge b.side i (v i) - T * mass (v i) =
      expect F (fun X ↦ H i X * ‖U X‖^2) := by
    have hk := (ho i).cont.1
    have hL : Continuous (fun X ↦ chargeValue b.side i X * ‖V i X‖^2 * ‖U X‖^2) :=
      ((continuous_chargeValue b.side_pos _).mul (hk.norm.pow _)).mul (hu.cont.1.norm.pow _)
    have hR : Continuous (fun X ↦ T * (‖V i X‖^2 * ‖U X‖^2)) :=
      continuous_const.mul ((hk.norm.pow _).mul (hu.cont.1.norm.pow _))
    obtain ⟨ha,hb⟩ := selection_charge b.side_pos hv hw i
    rw [ha,hb,← expect_scale,← expect_sub hF.lp hL hR]
    congr 1
    funext X
    simp only [T,H,picked,CoulombBEC.pressure,V]
    ring
  have hh := pick_finset hF.lp (continuous_pressure b.side_pos)
    (by positivity : (0:ℝ) ≤ 8*b.N) ho hr hs hD (h.pressure hl hF)
    univ ∅ (disjoint_empty_right _) hu
  simp only [sum_empty,zero_add,sum_mul] at hh
  rw [expect_sum hF.lp _ (fun i _ ↦ hc i)] at hh
  rw [← sub_le_iff_le_add, mul_sum,← sum_sub_distrib]
  exact (sum_congr rfl fun i _ ↦ he i).trans_le hh

end CoulombBEC
