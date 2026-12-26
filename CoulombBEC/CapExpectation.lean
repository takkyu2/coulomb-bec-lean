module

public import CoulombBEC.PotentialPrice

/-!
# Removal of the cap in the mean against the actual ground wave
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {f : Amp b.N} {F : FieldFn b.N}

theorem Ground.capped_mean (h : Ground b f) (hF : RealWave F f) (hl : 1 < b.side/2) :
    Tendsto (fun ρ ↦ expect F (cappedEnergy b ρ)) (𝓝[>] (0:ℝ))
      (𝓝 (form b.side f - kinetic b.side f)) := by
  obtain ⟨hi,he⟩ := h.point_expectation hF hl
  rw [← he]
  unfold expect
  refine tendsto_integral_filter_of_dominated_convergence
    (fun X ↦ |pointEnergy b X * ‖F X‖^2| + |capBase b| * ‖F X‖^2) ?_ ?_
      (hi.abs.add ((normSq_int hF.lp).const_mul _)) ?_
  · filter_upwards [self_mem_nhdsWithin] with ρ hr
    exact (expect_int hF.lp (cappedEnergy_cont b hr)).aestronglyMeasurable
  · filter_upwards with ρ
    filter_upwards [clearance_ae b.side_pos] with X hx
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg ‖F X‖),← add_mul]
    refine mul_le_mul_of_nonneg_right (abs_le.mpr ⟨?_,?_⟩) (sq_nonneg _)
    · linarith only [cap_floor hl ρ X,le_abs_self (capBase b), abs_nonneg (pointEnergy b X)]
    · exact (cappedEnergy_le ρ hx).trans
        (le_add_of_le_of_nonneg (le_abs_self _) (abs_nonneg _))
  · filter_upwards [clearance_ae b.side_pos] with X hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Clearance.cap_limit (b:=b) hx] with ρ hr
    exact congrArg (· * ‖F X‖^2) hr.symm

end CoulombBEC
