module

public import CoulombBEC.AxisDivergence
public import CoulombBEC.ShortLift

/-!
# Periodization of compactly supported coordinate jets
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {R ℓ : ℝ} {i j : Fin N} {a : Three} {u v : Space → ℝ}

def liftPair (ℓ : ℝ) (i j : Fin N) (X : Torus N) := siteLift ℓ (relativeSite i j X)

theorem short_axis_deriv (hl : 0 < ℓ) (hs : R < ℓ/2)
    (hu : ∀ x, R ≤ ‖x‖ → u x = 0) (hv : ∀ x, R ≤ ‖x‖ → v x = 0)
    (he : ∀ x, HasDerivAt (fun s : ℝ ↦ u (x + s • axisUnit a)) (v x) 0) (z : Site) :
    HasDerivAt (fun s ↦ u (siteLift ℓ (z + axisShift ℓ s a))) (v (siteLift ℓ z)) 0 := by
  by_cases hz : siteRadius ℓ z < ℓ/2
  · exact (he _).congr_of_eventuallyEq ((lift_local_axis hl hz a).mono
      fun s h ↦ congrArg u h)
  have hr : R < siteRadius ℓ z := hs.trans_le (le_of_not_gt hz)
  have ht : Continuous (fun s ↦ siteRadius ℓ (z + axisShift ℓ s a)) := by
    apply (siteRadius_cont ℓ).comp
    refine continuous_const.add (continuous_pi fun c ↦ ?_)
    by_cases hc : c = a
    · simp only [hc,axisShift,Pi.single_eq_same]
      fun_prop
    simp only [axisShift,Pi.single_eq_of_ne hc]
    exact continuous_const
  rw [hv _ (by rw [lift_norm hl]; exact hr.le)]
  refine (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq ?_
  have h0 : R < siteRadius ℓ (z + axisShift ℓ 0 a) := by simpa [shift_axis_zero]
  filter_upwards [ht.continuousAt.eventually (lt_mem_nhds h0)] with s hh
  exact hu _ (by rw [lift_norm hl]; exact le_of_lt hh)

theorem short_bound (hu : ∀ x, R ≤ ‖x‖ → u x = 0) (hc : Continuous u) :
    ∃ C : ℝ, ∀ x, ‖u x‖ ≤ C := by
  refine (HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0:Space) R) ?_).exists_bound_of_continuous hc
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun h ↦ hx (hu x h.le)

theorem short_jet (hl : 0 < ℓ) (hs : R < ℓ/2) (hne : i ≠ j)
    (hc : Continuous u) (hd : Continuous v)
    (hu : ∀ x, R ≤ ‖x‖ → u x = 0) (hv : ∀ x, R ≤ ‖x‖ → v x = 0)
    (he : ∀ x, HasDerivAt (fun s : ℝ ↦ u (x + s • axisUnit a)) (v x) 0) :
    ScalarJet ℓ (i,a) (fun X ↦ u (liftPair ℓ i j X)) (fun X ↦ v (liftPair ℓ i j X)) := by
  obtain ⟨C,hC⟩ := short_bound hu hc
  obtain ⟨D,hD⟩ := short_bound hv hd
  have hm : Measurable (liftPair ℓ i j) :=
    (siteLift_measurable ℓ).comp (relativeSite_preserving hne).measurable
  refine ⟨hc.measurable.comp hm,hd.measurable.comp hm,⟨C,fun _ ↦ hC _⟩,⟨D,fun _ ↦ hD _⟩,?_⟩
  intro X t
  have hh := short_axis_deriv hl hs hu hv he (relativeSite i j (X + displacement ℓ t (i,a)))
  rw [hasDerivAt_iff_tendsto_slope_zero] at hh ⊢
  simp only [zero_add,shift_axis_zero,add_zero,displacement_sum,← add_assoc,liftPair,
    relativeSite_displace hne] at hh ⊢
  exact hh

end CoulombBEC
