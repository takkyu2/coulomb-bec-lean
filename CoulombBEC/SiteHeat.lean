module

public import CoulombBEC.HeatSeries
public import CoulombBEC.CloudChart

/-!
# Heat kernels on physical three-dimensional tori with Haar probability normalization
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real
attribute [local instance] site_neg_invariant
variable {ℓ s t : ℝ}

def siteHeat (ℓ s : ℝ) (z : Site) := (siteSeries (heat ℓ s) z).re

theorem siteHeat_cont (hl : 0 < ℓ) (hs : 0 < s) : Continuous (siteHeat ℓ s) :=
  Complex.continuous_re.comp (siteSeries_cont (heat_sum hl hs).summable)

theorem siteHeat_series (hl : 0 < ℓ) (hs : 0 < s) :
    (fun z ↦ (siteHeat ℓ s z:ℂ)) = siteSeries (heat ℓ s) :=
  funext (siteSeries_real (heat_sum hl hs).summable (fun _ ↦ by simp [heat]))

theorem siteHeat_coeff (hl : 0 < ℓ) (hs : 0 < s) (p : Wave) :
    siteCoeff (fun z ↦ (siteHeat ℓ s z:ℂ)) p = (heat ℓ s p:ℂ) := by
  rw [siteHeat_series hl hs,siteSeries_coeff (heat_sum hl hs).summable]

theorem siteHeat_mass (hl : 0 < ℓ) (hs : 0 < s) : (∫ z, siteHeat ℓ s z) = 1 := by
  simpa [siteCoeff,heat,integral_complex_ofReal] using siteHeat_coeff hl hs 0

theorem siteHeat_even (hl : 0 < ℓ) (hs : 0 < s) (z : Site) :
    siteHeat ℓ s (-z) = siteHeat ℓ s z := by
  have he : siteSeries (heat ℓ s) (-z) = conj (siteSeries (heat ℓ s) z) := by
    refine (siteSeries_sum (heat_sum hl hs).summable (-z)).unique
      (((siteSeries_sum (heat_sum hl hs).summable z).map
        (starRingEnd ℂ) Complex.continuous_conj).congr_fun fun p ↦ ?_)
    simp only [Function.comp_apply,map_mul,Complex.conj_ofReal,wave_inv]
  rw [siteHeat,siteHeat,he,Complex.conj_re]

theorem siteHeat_semigroup (hl : 0 < ℓ) (hs : 0 < s) (ht : 0 < t) :
    siteConv (siteHeat ℓ s) (siteHeat ℓ t) = siteHeat ℓ (s+t) := by
  have hu := cont_int (μ:=volume) (siteHeat_cont hl hs)
  have hv := siteHeat_cont hl ht
  have hh := heat_sum hl (add_pos hs ht)
  have he := kernel_fourier (siteConv_cont hu hv) hh.summable (fun p ↦ by
    rw [siteConv_coeff hu (cont_int hv),siteHeat_coeff hl hs,siteHeat_coeff hl ht,
      ← Complex.ofReal_mul,heat,heat,heat,← Real.exp_add,neg_add,add_mul])
  rw [← siteHeat_series hl (add_pos hs ht)] at he
  exact funext fun z ↦ Complex.ofReal_injective (congrFun he z)

theorem heat_size (hl : 0 < ℓ) (hs : 0 < s) (z : Site) :
    |siteHeat ℓ s z| ≤ partitionZ ℓ s := by
  have hb : Summable (fun p ↦ ‖(heat ℓ s p:ℂ) * waveFn p z‖) := by
    simpa only [norm_mul,wave_norm,Complex.norm_real,mul_one] using (heat_sum hl hs).summable.norm
  exact (Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm hb).trans_eq (by
    simp only [norm_mul,wave_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (heat_pos ..),partitionZ]))

def heatHeight := 4*(1 + shellConstant)

theorem heat_height_pos : 0 < heatHeight := by
  have := shellConstant_pos
  unfold heatHeight
  positivity

theorem siteHeat_bound (hl : 1 ≤ ℓ) (hs : 0 < s) (ht : s ≤ 1) (z : Site) :
    |siteHeat ℓ s z| ≤ heatHeight * ℓ^3 / (√s)^3 := by
  have hp := zero_lt_one.trans_le hl
  have hx := Real.sqrt_pos.mpr hs
  have hh : 1 ≤ ℓ * (√s)⁻¹ := by
    rw [← div_eq_mul_inv,one_le_div hx]
    exact (Real.sqrt_le_one.mpr ht).trans hl
  have he : heat ℓ s = heat (ℓ*(√s)⁻¹) 1 := by
    funext p
    rw [heat,heat,energy,energy,radius_scale (inv_pos.mpr hx),div_inv_eq_mul,
      mul_pow,Real.sq_sqrt hs.le]
    ring_nf
  refine (heat_size hp hs z).trans ?_
  rw [partitionZ,he]
  have hu := partitionZ_upper (zero_lt_one.trans_le hh) zero_lt_one
  rw [min_eq_right (by norm_num : (1:ℝ)/2 ≤ 1)] at hu
  refine hu.trans ?_
  have hb := one_le_pow₀ hh (n:=3)
  rw [heatHeight,show 4*(1+shellConstant)*ℓ^3 / (√s)^3 =
    4*(1+shellConstant)*(ℓ*(√s)⁻¹)^3 by field_simp]
  linarith only [hb]

end CoulombBEC
