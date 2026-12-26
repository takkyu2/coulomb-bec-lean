module

public import CoulombBEC.PairChart

/-!
# Differentiating compact shapes at a variable physical length scale
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open scoped ContDiff

variable {N : ℕ} {ℓ s : ℝ} {f : Space → ℝ} {i j : Fin N}

structure LocalShape (f : Space → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  support : ∀ x, 1 < ‖x‖ → f x = 0

def partial3 (a : Three) (f : Space → ℝ) (x : Space) := fderiv ℝ f x (axisUnit a)

theorem LocalShape.next (h : LocalShape f) (a : Three) : LocalShape (partial3 a f) := by
  refine ⟨(h.smooth.fderiv_right (by simp)).clm_apply contDiff_const,?_⟩
  intro x hx
  have he : f =ᶠ[𝓝 x] fun _ ↦ 0 :=
    (continuous_norm.continuousAt.eventually (lt_mem_nhds hx)).mono fun y hy ↦ h.support _ hy
  rw [partial3,he.fderiv_eq]
  simp

theorem LocalShape.bound (h : LocalShape f) : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := by
  apply HasCompactSupport.exists_bound_of_continuous _ h.smooth.continuous
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Space) 1)
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun hy ↦ hx (h.support _ hy)

def scaledShape (ℓ s : ℝ) (i j : Fin N) (f : Space → ℝ) (X : Torus N) :=
  f (s⁻¹ • liftPair ℓ i j X)

theorem scaled_norm (hl : 0 < ℓ) (hs : 0 < s) (i j : Fin N) (X : Torus N) :
    ‖s⁻¹ • liftPair ℓ i j X‖ = siteRadius ℓ (relativeSite i j X) / s := by
  rw [norm_smul,norm_inv,Real.norm_of_nonneg hs.le,liftPair,lift_norm hl,inv_mul_eq_div]

theorem pair_radius_cont (ℓ : ℝ) (i j : Fin N) :
    Continuous (fun X ↦ siteRadius ℓ (relativeSite i j X)) :=
  (siteRadius_cont ℓ).comp ((continuous_site i).sub (continuous_site j))

theorem LocalShape.outside (h : LocalShape f) (hl : 0 < ℓ) (hs : 0 < s) {X : Torus N}
    (hx : s < siteRadius ℓ (relativeSite i j X)) :
    scaledShape ℓ s i j f =ᶠ[𝓝 X] 0 := by
  filter_upwards [(pair_radius_cont ℓ i j).continuousAt.eventually (lt_mem_nhds hx)] with Y hy
  apply h.support
  rw [scaled_norm hl hs,one_lt_div hs]
  exact hy

theorem LocalShape.scaled (h : LocalShape f) (hl : 0 < ℓ) (hs : 0 < s) (hr : s < ℓ/2)
    (i j : Fin N) : BoxSmooth ℓ (scaledShape ℓ s i j f) := by
  rw [BoxSmooth,contDiff_iff_contDiffAt]
  intro x
  by_cases hx : siteRadius ℓ (relativeSite i j (wrap ℓ x)) < ℓ/2
  · have he : ContDiff ℝ ∞ (fun y ↦ f (s⁻¹ • (liftPair ℓ i j (wrap ℓ x) +
        (siteDiff i j y - siteDiff i j x)))) :=
      h.smooth.comp (by fun_prop)
    exact he.contDiffAt.congr_of_eventuallyEq ((pair_chart hl i j hx).mono
      fun y hy ↦ congrArg (fun z ↦ f (s⁻¹ • z)) hy)
  exact contDiffAt_const.congr_of_eventuallyEq
    ((h.outside hl hs (hr.trans_le (not_lt.mp hx))).comp_tendsto (wrap_cont ℓ).continuousAt)

end CoulombBEC
