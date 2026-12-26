module

public import CoulombBEC.SmearScale

/-!
# Torus coefficients of a compact radial function, including the zero frequency
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real
open scoped ContDiff
variable {ℓ R r : ℝ}
attribute [local instance] site_neg_invariant

theorem radial_coeff (hl : 0 < ℓ) (g : ℝ → ℝ)
    (hg : Integrable (fun z ↦ g (siteRadius ℓ z)) volume)
    (hs : ∀ r, ℓ/2 ≤ r → g r = 0) (p : Wave) :
    siteCoeff (fun z ↦ (g (siteRadius ℓ z) : ℂ)) p =
      (((∫ x : Space, cos (inner ℝ x (point (mesh ℓ) p)) * g ‖x‖) / ℓ^3 : ℝ) : ℂ) := by
  let F := fun z : Site ↦ waveFn (-p) z * (g (siteRadius ℓ z) : ℂ)
  have hi : Integrable F volume :=
    hg.ofReal.bdd_mul (waveFn (-p)).continuous.aestronglyMeasurable
      (c := 1) (Eventually.of_forall fun z ↦ (wave_norm _ z).le)
  have he : conj (∫ z, F z) = ∫ z, F z := by
    rw [← integral_conj,← integral_neg_eq_self F volume]
    simp only [F,map_mul,Complex.conj_ofReal,wave_inv,siteRadius_neg]
  refine (Complex.conj_eq_iff_re.mp he).symm.trans ?_
  congr 1
  have h : (∫ z, (F z).re) = (∫ z, F z).re := integral_re hi
  rw [← h]
  let G := fun (r : ℝ) (z : Site) ↦ waveCos z p * g r
  have ht (r) (h : ℓ/2 ≤ r) (z) : G r z = 0 := by simp [G,hs r h]
  have hx (x : Space) : G ‖x‖ (shiftBy ℓ x) =
      cos (inner ℝ x (point (mesh ℓ) p)) * g ‖x‖ := by
    unfold G
    rw [waveCos_eq,shiftBy_phase,Complex.exp_ofReal_mul_I_re]
  have hv : (∫ z, (F z).re) = ∫ z, G (siteRadius ℓ z) z := by simp [F,G,waveCos]
  rw [hv,short_integral hl G ht]
  simp_rw [hx]
  rw [smul_eq_mul,inv_mul_eq_div]

theorem loss_lp (hl : 0 < ℓ) (hr : 0 < R) (hs : R < ℓ/2) :
    MemLp (lossKernel ℓ R) 2 volume := by
  have hc := (smear_regular.dilate hr).smooth.continuous
  have hm : Measurable (lossKernel ℓ R) :=
    ((hc.measurable.comp (siteRadius_cont ℓ).measurable).div
      (siteRadius_cont ℓ).measurable).div_const _
  have ha := hm.aestronglyMeasurable (μ:=volume)
  let c := profileSup smearProfile / (4*π)
  refine (memLp_two_iff_integrable_sq_norm ha).mpr
    (((ballKernel_int hl hr hs 0).const_mul (c^2)).mono_nonneg
      (ha.norm.pow 2) (ae_of_all _ fun _ ↦ sq_nonneg _) ?_)
  filter_upwards with z
  rw [Real.norm_eq_abs,sq_abs,← ballKernel_sq,← mul_pow]
  exact pow_le_pow_left₀ (loss_nn hr (radius_nn hl z)) (loss_finite hr (radius_nn hl z)) _

theorem loss_coeff (hl : 0 < ℓ) (hr : 0 < R) (hs : R < ℓ/2) (p : Wave) :
    siteCoeff (fun z ↦ (lossKernel ℓ R z:ℂ)) p =
      ((radTransform (smearAt R) (point (mesh ℓ) p) / (4*π) / ℓ^3 : ℝ) : ℂ) := by
  refine (radial_coeff hl (lossRad R) ((loss_lp hl hr hs).integrable (by norm_num))
    (fun _ h ↦ lossFar hr (hs.le.trans h)) p).trans ?_
  simp only [lossRad,radTransform,← integral_div,mul_div_assoc]

def smearSymbol (ℓ R : ℝ) (p : Wave) :=
  radTransform (deriv (deriv (smearAt R))) (point (mesh ℓ) p) / (4*π)

theorem smear_coeff (hl : 0 < ℓ) (hr : 0 < R) (hs : R < ℓ/2) (p : Wave) :
    siteCoeff (fun z ↦ (smearKernel ℓ R z:ℂ)) p =
      ((smearSymbol ℓ R p / ℓ^3 : ℝ) : ℂ) := by
  refine (radial_coeff hl (smearRad R) ((smear_cont hr ℓ).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))
    (fun _ h ↦ smearRad_far hr (hs.le.trans h)) p).trans ?_
  unfold smearSymbol radTransform
  congr 2
  rw [← integral_div]
  refine integral_congr_ae ?_
  have h0 : ∀ᵐ x : Space, x ≠ 0 := by simp [ae_iff]
  filter_upwards [h0] with x hx
  rw [← smear_density hr (norm_pos_iff.mpr hx),mul_div_assoc]

theorem smear_total (hl : 0 < ℓ) (hr : 0 < R) (hs : R < ℓ/2) :
    (∫ z, smearKernel ℓ R z) = 1/ℓ^3 := by
  have he := smear_coeff hl hr hs 0
  have hb := smear_charge hr 0
  simp only [coreDefect,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,zero_mul,add_zero] at hb
  simp only [siteCoeff,neg_zero,wave_zero,one_mul,integral_complex_ofReal,smearSymbol,
    point_zero,hb,div_self (show 4*π ≠ 0 by positivity),Complex.ofReal_inj] at he
  exact he

end CoulombBEC
