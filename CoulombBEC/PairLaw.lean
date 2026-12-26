module

public import CoulombBEC.PairAction
public import CoulombBEC.PairSeries
public import CoulombBEC.PositionLaw

/-!
# Bounded position marginal of every labelled operator-domain wave
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {i j : Fin N} {F : FieldFn N} {f : Amp N}

theorem siteCoeff_bound {U : Site → ℂ} (q : Wave) :
    ‖siteCoeff U q‖ ≤ ∫ z, ‖U z‖ := by
  simpa only [siteCoeff,norm_mul,wave_norm,one_mul] using
    norm_integral_le_integral_norm (μ := volume) (fun z ↦ waveFn (-q) z * U z)

theorem Regular.pair_event (hf : Regular ℓ f) (hl : 0 < ℓ) (h : i ≠ j) (ha : RealWave F f)
    {T : Set Site} (ht : MeasurableSet T) :
    (∫ X in relativeSite i j ⁻¹' T, ‖F X‖^2) ≤
      volume.real T * ∑' q, corrAbs f f (transfer i j q) := by
  let U : Site → ℂ := T.indicator (fun _ ↦ 1)
  have hu : MemLp U 2 volume := (memLp_const _).indicator ht.nullMeasurableSet
  have hp : MeasurableSet (relativeSite i j ⁻¹' T) := (relativeSite_preserving h).measurable ht
  have ht' : pairAct i j U F = (relativeSite i j ⁻¹' T).indicator F := by
    funext X
    by_cases hx : relativeSite i j X ∈ T <;> simp [pairAct,U,hx]
  have hv : MemLp (pairAct i j U F) 2 volume := by
    rw [ht']; exact ha.lp.indicator hp.nullMeasurableSet
  have he (q) : ‖siteCoeff U q‖ ≤ volume.real T := by
    refine (siteCoeff_bound (U := U) q).trans_eq ?_
    have hh (z) : ‖U z‖ = T.indicator (fun _ ↦ (1:ℝ)) z := by
      by_cases hz : z ∈ T <;> simp [U,hz]
    simp only [hh,integral_indicator ht,setIntegral_const,smul_eq_mul,mul_one]
  have hs : Summable (fun q ↦ volume.real T * corrAbs f f (transfer i j q)) :=
    (hf.abs.corr_summable hf.abs hl h).mul_left _
  have hi := ha.pair_against ha h hu hv (hs.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (norm_nonneg _) (corrAbs_nonneg _ _ _)) (fun q ↦
      mul_le_mul_of_nonneg_right (he q) (corrAbs_nonneg _ _ _)))
  have hu' : wavePair F (pairAct i j U F) =
      ((∫ X in relativeSite i j ⁻¹' T, ‖F X‖^2):ℝ) := by
    rw [wavePair,ht',← integral_indicator hp,← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun X ↦ ?_)
    by_cases hx : X ∈ relativeSite i j ⁻¹' T
    · simp [hx,← Complex.normSq_eq_conj_mul_self,Complex.sq_norm]
    simp [hx]
  have hn := (norm_tsum_le_tsum_norm hi.summable.norm).trans
    (hi.summable.norm.tsum_le_tsum (fun q ↦ by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (he q) (corrAbs_bound ha.square ha.square _)
      (abs_nonneg _) ENNReal.toReal_nonneg) hs)
  rw [hi.tsum_eq,hu',Complex.norm_real,Real.norm_eq_abs,tsum_mul_left] at hn
  exact (le_abs_self _).trans hn

theorem Regular.pair_law (hf : Regular ℓ f) (hl : 0 < ℓ) (h : i ≠ j) (ha : RealWave F f) :
    (positionLaw F).map (relativeSite i j) ≤
      ENNReal.ofReal (∑' q, corrAbs f f (transfer i j q)) • volume := by
  refine Measure.le_iff.mpr fun T ht ↦ ?_
  have hv := (relativeSite_preserving h).measurable
  rw [Measure.map_apply hv ht,positionLaw_apply ha (hv ht),smul_apply,smul_eq_mul]
  refine (ENNReal.ofReal_le_ofReal (hf.pair_event hl h ha ht)).trans_eq ?_
  rw [mul_comm,ENNReal.ofReal_mul (tsum_nonneg (fun _ ↦ corrAbs_nonneg _ _ _)),
    measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

end CoulombBEC
