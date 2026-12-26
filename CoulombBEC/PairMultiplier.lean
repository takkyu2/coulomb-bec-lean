module

public import CoulombBEC.PairLaw
public import CoulombBEC.LogWeight
public import CoulombBEC.ShortFourier

/-!
# Square-integrable pair interactions act on the entire operator domain
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {N : ℕ} {ℓ R : ℝ} {i j : Fin N} {F : FieldFn N} {f : Amp N}

theorem Regular.pair_lp (hf : Regular ℓ f) (hl : 0 < ℓ) (h : i ≠ j) (ha : RealWave F f)
    {U : Site → ℂ} (hu : MemLp U 2 volume) :
    MemLp (pairAct i j U F) 2 volume := by
  have hm := relativeSite_preserving h
  have ha' := (hu.comp_measurePreserving hm).aestronglyMeasurable.mul ha.lp.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm ha').mpr
  have ht := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hv := (ht.smul_measure ENNReal.ofReal_ne_top).mono_measure (hf.pair_law hl h ha)
  have he := (integrable_map_measure hv.aestronglyMeasurable hm.measurable.aemeasurable).mp hv
  simpa only [Pi.mul_apply,Function.comp_apply,norm_mul,mul_pow] using (position_int ha.lp).mp he

theorem siteCore_L2 (hl : 0 < ℓ) (hr : 0 < R) (hs : R < ℓ/2) :
    MemLp (fun z ↦ (siteCore ℓ R z:ℂ)) 2 volume := by
  have hi := siteCore_int hl hr hs
  have hm := Complex.continuous_ofReal.comp_aestronglyMeasurable hi.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hm).mpr
    (((ballKernel_int hl hr hs 0).div_const ((4*π)^2)).mono_nonneg
      (hm.norm.pow 2) (ae_of_all _ fun _ ↦ sq_nonneg _) ?_)
  filter_upwards with z
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,← ballKernel_sq,← div_pow]
  exact pow_le_pow_left₀ (siteCore_nn hl R z) (siteCore_le hl hr z) _

theorem centeredCore_L2 (hl : 0 < ℓ) (hr : 0 < R) (hs : R < ℓ/2) :
    MemLp (fun z ↦ (centeredCore ℓ R z:ℂ)) 2 volume := by
  simp only [centeredCore,Complex.ofReal_sub]
  exact (siteCore_L2 hl hr hs).sub (memLp_const _)

end CoulombBEC
