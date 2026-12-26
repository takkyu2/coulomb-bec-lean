module

public import CoulombBEC.ScaledShape

/-!
# Physical signs and the scale factor for pair derivatives
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open scoped ContDiff

variable {N : ℕ} {ℓ s : ℝ} {f : Space → ℝ} {i j : Fin N} {X : Torus N}

theorem pair_orbit (hl : 0 < ℓ) {i j : Fin N}
    (hx : siteRadius ℓ (relativeSite i j X) < ℓ/2) (a : Axis N) :
    ∀ᶠ t in 𝓝 (0:ℝ), liftPair ℓ i j (X + displacement ℓ t a) =
      liftPair ℓ i j X + (t * pairSign i j a.1) • axisUnit a.2 := by
  obtain ⟨x,rfl⟩ := wrap_onto hl X
  have ht : Tendsto (fun t : ℝ ↦ x + t • axisBasis a) (𝓝 0) (𝓝 x) := by
    simpa [ContinuousAt] using (show Continuous (fun t : ℝ ↦ x + t • axisBasis a)
      by fun_prop).continuousAt (x := 0)
  filter_upwards [ht.eventually (pair_chart hl i j hx)] with t h
  rwa [wrap_line,diff_axis] at h

theorem LocalShape.d_scaled (h : LocalShape f) (hl : 0 < ℓ) (hs : 0 < s) (hr : s < ℓ/2)
    (i j : Fin N) (a : Axis N) :
    axisD ℓ a (scaledShape ℓ s i j f) =
      (pairSign i j a.1 / s) • scaledShape ℓ s i j (partial3 a.2 f) := by
  funext X
  by_cases hx : siteRadius ℓ (relativeSite i j X) < ℓ/2
  · let y := s⁻¹ • liftPair ℓ i j X
    let v := (pairSign i j a.1 / s) • axisUnit a.2
    have hv : HasDerivAt (fun t : ℝ ↦ y + t • v) v 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add y
    have hd := (h.smooth.differentiable (by simp) (y + (0:ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 hv
    simp only [zero_smul,add_zero,v,map_smul,smul_eq_mul] at hd
    suffices he : (fun t ↦ scaledShape ℓ s i j f (X + displacement ℓ t a)) =ᶠ[𝓝 0]
        f ∘ (fun t : ℝ ↦ y + t • v) from (hd.congr_of_eventuallyEq he).deriv
    filter_upwards [pair_orbit hl hx a] with t ht
    simp only [scaledShape,ht,y,v,Function.comp_apply,smul_add,smul_smul,div_eq_mul_inv]
    rw [show s⁻¹ * (t * pairSign i j a.1) = t * (pairSign i j a.1 * s⁻¹) by ring]
  have hh := hr.trans_le (le_of_not_gt hx)
  have he := (axisD_congr (h.outside hl hs hh) ℓ a).eq_of_nhds
  rw [he,show axisD ℓ a (0 : Torus N → ℝ) = 0 from axisD_const ℓ a 0,
    Pi.smul_apply,((h.next a.2).outside hl hs hh).eq_of_nhds,Pi.zero_apply,smul_zero]

end CoulombBEC
