module

public import CoulombBEC.CappedCost
public import CoulombBEC.WeightedHeat

/-!
# Potential expectation on the exact, possibly nonsmooth, canonical ground state
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {f : Amp b.N} {F : FieldFn b.N} {ρ r : ℝ}

theorem Ground.point_expectation (h : Ground b f) (hF : RealWave F f) (hl : 1 < b.side/2) :
    Integrable (fun X ↦ pointEnergy b X * ‖F X‖^2) volume ∧
      expect F (pointEnergy b) = form b.side f - kinetic b.side f := by
  have hu := green_kernel zero_lt_one hl
  have hv := hu.act h.eigen.regular hF
  have he (X : Torus b.N) : (conj (F X) * potentialAct b (greenKernel b.side 1) F X).re =
      pointEnergy b X * ‖F X‖^2 := by
    rw [potentialAct,mul_left_comm,Complex.conj_mul',← Complex.ofReal_pow,
      ← Complex.ofReal_mul,Complex.ofReal_re]
    rfl
  have hi := ((conjugate_lp hF.lp).integrable_mul hv).re
  have hh := wavePair_realpart hF.lp hv
  rw [hu.matrix h.eigen.regular hF hF,Complex.ofReal_re] at hh
  change Integrable (fun X ↦ (conj (F X) * potentialAct b (greenKernel b.side 1) F X).re) volume at hi
  simp only [he] at hi hh
  exact ⟨hi,by rw [form,add_sub_cancel_left]; exact hh.symm⟩

theorem cappedEnergy_anti (b : Box) (hr : 0 < ρ) (hρ : ρ ≤ r) (X : Torus b.N) :
    cappedEnergy b r X ≤ cappedEnergy b ρ X := by
  unfold cappedEnergy pairPotential
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_)
    (by have := b.density_pos; positivity)
  unfold cappedGreen cappedCore
  exact add_le_add (sub_le_sub (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_left unitCore.nonneg (hr.trans_le (le_max_left _ _))
      (max_le_max hρ le_rfl)) (by positivity)) le_rfl) le_rfl

theorem Clearance.cap_limit {X : Torus b.N} (hx : Clearance b.side 0 X) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), cappedEnergy b ρ X = pointEnergy b X := by
  suffices ∀ᶠ ρ in 𝓝[>] (0:ℝ), Clearance b.side (ρ/2) X from
    this.mono (fun _ hr ↦ cappedEnergy_match hr)
  unfold Clearance
  refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ eventually_all.mpr fun h ↦ ?_
  filter_upwards [(eventually_lt_nhds (show 0 < sep b.side i j X by
    simpa using hx i j h)).filter_mono nhdsWithin_le_nhds] with ρ hr
  linarith

end CoulombBEC
