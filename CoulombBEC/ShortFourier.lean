module

public import CoulombBEC.CoulombCut

/-!
# Periodic short-range Green coefficients with the exact neutralizing subtraction
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {ℓ R : ℝ}

theorem coreTail_zero (hr : 0 < R) : coreTail R 0 = 1 := by
  rw [coreTail,(cut_flat hr).charge,div_self (by positivity)]

theorem core_wave_re (hl : 0 < ℓ) (hr : 0 < R) (hs : R < ℓ/2) (p : Wave) :
    (∫ z : Site, waveCos z p * siteCore ℓ R z) =
      radTransform (cutProfile R) (point (mesh ℓ) p) / (4*π) / ℓ^3 := by
  let F := fun (r : ℝ) (z : Site) ↦ waveCos z p * (radQuot (cutProfile R) r / (4*π))
  have h0 (r) (ht : ℓ/2 ≤ r) (z) : F r z = 0 := by
    simp [F,radQuot,cut_zero hr (hs.le.trans ht)]
  have he (x : Space) : F ‖x‖ (shiftBy ℓ x) =
      cos (inner ℝ x (point (mesh ℓ) p)) * radQuot (cutProfile R) ‖x‖ / (4*π) := by
    unfold F
    rw [waveCos_eq,shiftBy_phase,
      Complex.exp_ofReal_mul_I_re,mul_div_assoc]
  change (∫ z : Site, F (siteRadius ℓ z) z) = _
  rw [short_integral hl F h0]
  simp_rw [he]
  rw [integral_div,smul_eq_mul,inv_mul_eq_div,radTransform]

theorem core_wave_int (hl : 0 < ℓ) (hr : 0 < R) (hs : R < ℓ/2) (p : Wave) :
    Integrable (fun z : Site ↦ waveFn (-p) z * (siteCore ℓ R z : ℂ)) volume :=
  (siteCore_int hl hr hs).ofReal.bdd_mul (waveFn (-p)).continuous.aestronglyMeasurable
    (c := 1) (Eventually.of_forall fun z ↦ (wave_norm _ z).le)

theorem site_neg_invariant : (volume : Measure Site).IsNegInvariant := by
  have h1 : Measure.IsAddHaarMeasure (volume : Measure Site) := by infer_instance
  have h2 : Measure.Regular (volume : Measure Site) := by infer_instance
  infer_instance

attribute [local instance] site_neg_invariant

theorem core_wave (hl : 0 < ℓ) (hr : 0 < R) (hs : R < ℓ/2) (p : Wave) :
    (∫ z : Site, waveFn (-p) z * (siteCore ℓ R z : ℂ)) =
      ((radTransform (cutProfile R) (point (mesh ℓ) p) / (4*π) / ℓ^3 : ℝ) : ℂ) := by
  let F := fun z : Site ↦ waveFn (-p) z * (siteCore ℓ R z : ℂ)
  have hi : Integrable F volume := core_wave_int hl hr hs p
  have he : conj (∫ z, F z) = ∫ z, F z := by
    rw [← integral_conj,← integral_neg_eq_self F volume]
    simp only [F,map_mul,Complex.conj_ofReal,wave_inv,siteCore,siteRadius_neg]
  refine (Complex.conj_eq_iff_re.mp he).symm.trans ?_
  congr 1
  have h : (∫ z, (F z).re) = (∫ z, F z).re := integral_re hi
  rw [← h,← core_wave_re hl hr hs]
  simp [F,waveCos]

theorem centeredCore_integrable (hl : 0 < ℓ) (hr : 0 < R) (hs : R < ℓ/2) :
    Integrable (centeredCore ℓ R) volume :=
  (siteCore_int hl hr hs).sub (integrable_const _)

theorem centeredCore_wave (hl : 0 < ℓ) (hr : 0 < R) (hs : R < ℓ/2) (p : Wave) :
    (∫ z : Site, waveFn (-p) z * (centeredCore ℓ R z : ℂ)) =
      ((green ℓ p * (1 - coreTail R (point (mesh ℓ) p)) / ℓ^3 : ℝ) : ℂ) := by
  by_cases hp : p = 0
  · rw [hp]
    simp only [neg_zero,wave_zero,one_mul,green_zero,zero_mul,zero_div,Complex.ofReal_zero]
    have hh : (∫ z : Site, centeredCore ℓ R z) = 0 := by
      unfold centeredCore
      rw [integral_sub (siteCore_int hl hr hs) (integrable_const _)]
      simp
    exact (integral_ofReal (𝕜 := ℂ) (f := centeredCore ℓ R)).trans (by simp [hh])
  have hi : Integrable (fun z : Site ↦ waveFn (-p) z *
      ((∫ t, siteCore ℓ R t : ℝ) : ℂ)) volume :=
    (integrable_const _).bdd_mul (waveFn (-p)).continuous.aestronglyMeasurable
      (c := 1) (Eventually.of_forall fun z ↦ (wave_norm _ z).le)
  simp only [centeredCore,Complex.ofReal_sub,mul_sub]
  rw [integral_sub (core_wave_int hl hr hs p) hi,integral_mul_const,wave_integral,
    ite_eq_right (neg_ne_zero.mpr hp),zero_mul,sub_zero,core_wave hl hr hs p]
  congr 2
  have h := (cut_flat hr).point_charge (point (mesh ℓ) p)
  have he := energy_pos hl hp
  change 0 < ‖point (mesh ℓ) p‖^2 at he
  unfold green coreTail energy radius
  field_simp
  rw [eq_div_iff he.ne']
  linarith only [h]

end CoulombBEC
