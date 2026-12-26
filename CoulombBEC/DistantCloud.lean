module

public import CoulombBEC.CloudFiltered

/-!
# Replacing the unit cloud by a broad smoothing away from its core
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {ℓ R : ℝ}

theorem radius_diameter (hl : 0 < ℓ) (x : Site) : siteRadius ℓ x ≤ ℓ := by
  have he (a : Three) : ‖x a‖ ^2 ≤ (1:ℝ)/4 := by
    let v := AddCircle.equivIoc 1 (-1/2) (x a)
    have hv := v.property
    have ht : |(v:ℝ)| ≤ 1/2 := by
      apply abs_le.mpr
      constructor <;> linarith only [hv.1,hv.2]
    have hh : ‖((v:ℝ):UnitAddCircle)‖ = |(v:ℝ)| := by
      rw [AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero,abs_one]
      exact ht
    rw [show ‖x a‖ = |(v:ℝ)| by simpa only [v,AddCircle.coe_equivIoc] using hh]
    exact (pow_le_pow_left₀ (abs_nonneg _) ht 2).trans (by norm_num)
  apply le_of_sq_le_sq _ hl.le
  rw [radius_sq]
  refine mul_le_of_le_one_right (sq_nonneg _) ((sum_le_sum fun a _ ↦ he a).trans ?_)
  norm_num [Three]

theorem rowCloud_band (hl : 1 < b.side/2) (w : Bool) :
    CloudBand b.side 1 0 1 (rowCloud b.side w) := by
  have he := cloudAt_band hl zero_lt_one hl
  cases w
  · exact he
  exact he.conv b.side_pos zero_lt_one (smear_pdf b.side_pos zero_lt_one hl)

theorem broad_band (hl : 1 < b.side/2) (hr : 0 < R) (hs : R < b.side/2)
    (w : Bool) : CloudBand b.side R 0 1
      (siteConv (rowCloud b.side w) (cloudPDF b.side R)) := by
  have hp := smear_pdf b.side_pos zero_lt_one hl
  have hg : CloudBand b.side R 0 1 (siteConv (oneCloud b.side) (cloudPDF b.side R)) := by
    rw [oneCloud,siteConv_order (greenKernel_int b.side_pos hl) hp.cont (cloudPDF_cont hr _)]
    exact (cloudAt_band hl hr hs).conv b.side_pos hr hp
  cases w
  · exact hg
  change CloudBand _ _ _ _ (siteConv (siteConv (oneCloud b.side) (cloudPDF b.side 1)) _)
  rw [siteConv_order (cont_int (oneCloud_cont hl)) hp.cont (cloudPDF_cont hr _)]
  exact hg.conv b.side_pos hr hp

theorem rowCloud_match (hl : 1 < b.side/2) (hr : 0 < R) (hs : R < b.side/2)
    (w : Bool) (x : Site) (hx : R+2 < siteRadius b.side x) :
    siteConv (rowCloud b.side w) (cloudPDF b.side R) x =
      rowCloud b.side w x + neutralMass R / b.volume := by
  have hp := smear_pdf b.side_pos zero_lt_one hl
  have he := (green_kernel zero_lt_one hl).average_gain hr hs hp
  refine le_antisymm ?_ ?_
  · cases w
    · exact he x
    change siteConv (siteConv (oneCloud b.side) (cloudPDF b.side 1)) _ _ ≤ _
    have hi := cont_int (μ:=volume) (oneCloud_cont hl)
    rw [siteConv_order hi hp.cont (cloudPDF_cont hr _)]
    exact hp.shift_here (cont_int (siteConv_cont hi (cloudPDF_cont hr _))) hi x
      (fun y _ ↦ he y)
  have hb := rowCloud_drop hl hr hs w x
  rw [reached,ite_eq_right (not_le.mpr hx),mul_zero] at hb
  linarith only [hb]

end CoulombBEC
