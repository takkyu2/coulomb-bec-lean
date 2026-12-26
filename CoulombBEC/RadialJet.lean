module

public import CoulombBEC.RadialTorus

/-!
# Smooth profiles supported away from the charge, and the radial flux identity
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open scoped ContDiff

structure AwayJet (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  small : f =ᶠ[𝓝 0] fun _ ↦ 0
  compact : HasCompactSupport f

def radQuot (f : ℝ → ℝ) (r : ℝ) := f r / r

def radFlux (f : ℝ → ℝ) := radQuot (deriv (radQuot f))

variable {f g : ℝ → ℝ}

theorem AwayJet.zero (hf : AwayJet f) : f 0 = 0 := hf.small.eq_of_nhds

theorem AwayJet.diff (hf : AwayJet f) (r : ℝ) : HasDerivAt f (deriv f r) r :=
  ((contDiff_infty_iff_deriv.mp hf.smooth).1 r).hasDerivAt

theorem AwayJet.next (hf : AwayJet f) : AwayJet (deriv f) :=
  ⟨(contDiff_infty_iff_deriv.mp hf.smooth).2, by simpa using hf.small.deriv,
    hf.compact.deriv⟩

theorem AwayJet.mult (hf : AwayJet f) (r : ℝ) : f r = r * radQuot f r := by
  by_cases h : r = 0
  · simp [h,hf.zero]
  rw [radQuot,mul_div_cancel₀ _ h]

theorem AwayJet.over (hf : AwayJet f) : AwayJet (radQuot f) := by
  have hs : radQuot f =ᶠ[𝓝 0] fun _ ↦ 0 := by
    filter_upwards [hf.small] with x hx
    simp [radQuot,hx]
  refine ⟨contDiff_iff_contDiffAt.mpr fun r ↦ ?_,hs,?_⟩
  · by_cases hr : r = 0
    · subst r
      exact contDiffAt_const.congr_of_eventuallyEq hs
    exact hf.smooth.contDiffAt.div contDiffAt_id hr
  · unfold radQuot
    simp only [div_eq_mul_inv]
    exact hf.compact.mul_right (f' := fun r ↦ r⁻¹)

theorem AwayJet.flux (hf : AwayJet f) : AwayJet (radFlux f) := hf.over.next.over

theorem AwayJet.flux_eq (hf : AwayJet f) (r : ℝ) :
    3 * radFlux f r + r * deriv (radFlux f) r = radQuot (deriv (deriv f)) r := by
  have he : deriv f = fun s ↦ radQuot f s + s^2 * radFlux f s := by
    funext s
    have hd := ((hasDerivAt_id' s).mul (hf.over.diff s)).deriv
    rw [show (fun y ↦ y) * radQuot f = f from (funext hf.mult).symm,
      hf.over.next.mult s] at hd
    rw [hd,radFlux]
    ring
  have hd := ((hf.over.diff r).add
    (((hasDerivAt_id' r).pow 2).mul (hf.flux.diff r))).deriv
  change deriv (fun s ↦ radQuot f s + s^2 * radFlux f s) r = _ at hd
  rw [← he,hf.over.next.mult r] at hd
  simp only [Pi.pow_apply] at hd
  by_cases hr : r = 0
  · simp [hr,radQuot,hf.flux.zero]
  rw [radQuot,hd,radFlux]
  field_simp
  ring

theorem AwayJet.lift_compact (hf : AwayJet f) : HasCompactSupport (fun x : Space ↦ f ‖x‖) := by
  have ht := hf.compact
  rw [hasCompactSupport_iff_eventuallyEq,coclosedCompact_eq_cocompact] at ht ⊢
  exact ht.comp_tendsto (tendsto_norm_cocompact_atTop.mono_right atTop_le_cocompact)

theorem AwayJet.lift_cont (hf : AwayJet f) : Continuous (fun x : Space ↦ f ‖x‖) :=
  hf.smooth.continuous.comp continuous_norm

end CoulombBEC
