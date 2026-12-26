module

public import CoulombBEC.ConvolveSite

/-!
# Smearing a Coulomb point removes a positive local potential up to its mean
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

attribute [local instance] site_neg_invariant
variable {U V : Site → ℝ} {ℓ R : ℝ} {b : Box}
open Real

def cloudPDF (ℓ R : ℝ) (z : Site) := ℓ^3 * smearKernel ℓ R z
def neutralLoss (ℓ R : ℝ) (z : Site) := lossKernel ℓ R z - ∫ r, lossKernel ℓ R r

theorem cloudPDF_cont (hr : 0 < R) (ℓ : ℝ) : Continuous (cloudPDF ℓ R) :=
  continuous_const.mul (smear_cont hr ℓ)

theorem cloudPDF_total (hl : 0 < ℓ) (hr : 0 < R) (hs : R < ℓ/2) :
    (∫ z, cloudPDF ℓ R z) = 1 := by
  unfold cloudPDF
  rw [integral_const_mul,smear_total hl hr hs,mul_div_cancel₀ _ (by positivity)]

theorem cloudPDF_coeff (hl : 0 < ℓ) (hr : 0 < R) (hs : R < ℓ/2) (p : Wave) :
    siteCoeff (fun z ↦ (cloudPDF ℓ R z:ℂ)) p = (smearSymbol ℓ R p:ℂ) := by
  have he : siteCoeff (fun z ↦ (cloudPDF ℓ R z:ℂ)) p =
      ((ℓ^3:ℝ):ℂ) * siteCoeff (fun z ↦ (smearKernel ℓ R z:ℂ)) p := by
    simp only [siteCoeff,cloudPDF,Complex.ofReal_mul,← integral_const_mul,
      mul_left_comm (waveFn (-p) _) ((ℓ^3:ℝ):ℂ)]
  rw [he,smear_coeff hl hr hs,← Complex.ofReal_mul,mul_div_cancel₀ _ (by positivity)]

theorem neutral_coeff (hl : 0 < ℓ) (hr : 0 < R) (hs : R < ℓ/2) (p : Wave) :
    siteCoeff (fun z ↦ (neutralLoss ℓ R z:ℂ)) p =
      ((green ℓ p * (1 - smearSymbol ℓ R p) / ℓ^3 : ℝ) : ℂ) := by
  have ht := (loss_lp hl hr hs).integrable (by norm_num)
  by_cases hp : p = 0
  · subst p
    simp only [siteCoeff,neg_zero,wave_zero,one_mul,green_zero,zero_mul,zero_div,
      integral_complex_ofReal,neutralLoss,integral_sub ht (integrable_const _)]
    simp
  have hw := wave_int (integrable_const (μ:=volume) (∫ t, lossKernel ℓ R t)) p
  simp only [siteCoeff,neutralLoss,Complex.ofReal_sub,mul_sub]
  rw [integral_sub (wave_int ht p) hw,integral_mul_const,wave_integral,
    ite_eq_right (neg_ne_zero.mpr hp),zero_mul,sub_zero]
  change siteCoeff (fun z ↦ (lossKernel ℓ R z:ℂ)) p = _
  rw [loss_coeff hl hr hs]
  congr 2
  have h := smear_charge hr (point (mesh ℓ) p)
  unfold coreDefect at h
  have he := energy_pos hl hp
  change 0 < ‖point (mesh ℓ) p‖^2 at he
  unfold green smearSymbol energy radius
  field_simp
  rw [eq_div_iff he.ne']
  linarith only [h]

theorem SiteKernel.redistribute (hu : SiteKernel b U (green b.side))
    (hr : 0 < R) (hs : R < b.side/2) :
    U =ᵐ[volume] fun z ↦ siteConv U (cloudPDF b.side R) z + neutralLoss b.side R z := by
  have hi := hu.real_lp.integrable (by norm_num)
  have hv := cloudPDF_cont hr b.side
  have hc := siteConv_cont hi hv
  have hm : MemLp (fun z ↦ (siteConv U (cloudPDF b.side R) z:ℂ)) 2 volume :=
    (Complex.continuous_ofReal.comp hc).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hp : MemLp (fun z ↦ (neutralLoss b.side R z:ℂ)) 2 volume := by
    have ht := (loss_lp b.side_pos hr hs).sub
      (memLp_const (μ:=volume) (∫ r, lossKernel b.side R r))
    exact ht.ofReal
  have he (p) : siteCoeff (fun z ↦ (U z:ℂ)) p =
      siteCoeff (fun z ↦ (siteConv U (cloudPDF b.side R) z:ℂ) +
        (neutralLoss b.side R z:ℂ)) p := by
    rw [hu.symbol,siteCoeff_add hm hp,siteConv_coeff hi
      (hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      hu.symbol,cloudPDF_coeff b.side_pos hr hs,neutral_coeff b.side_pos hr hs,Box.volume]
    push_cast
    ring
  filter_upwards [site_unique hu.lp (hm.add hp) he] with z hz
  exact Complex.ofReal_injective (hz.trans (Complex.ofReal_add ..).symm)

end CoulombBEC
