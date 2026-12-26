module

public import CoulombBEC.HeatLimit

/-!
# Integrating the heat multiplier over a bounded interval including the zero eigenvalue
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

variable {ℓ M s t : ℝ} {a : Wave → ℝ}

theorem heat_time (hM : 0 ≤ M) (t : ℝ) :
    (∫ s in Set.Ioc 0 M, Real.exp (-s*t) * t) = 1 - Real.exp (-M*t) := by
  by_cases ht : t = 0
  · simp [ht]
  rw [← intervalIntegral.integral_of_le hM,intervalIntegral.integral_mul_const]
  simp_rw [show ∀ s, -s*t = (-t)*s from fun s ↦ by ring]
  rw [intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr ht),integral_exp,
    mul_zero,Real.exp_zero,smul_eq_mul]
  field_simp
  ring

theorem heat_dom (ℓ : ℝ) (a : Wave → ℝ) (r : Site) (p : Wave) (hs : 0 ≤ s) :
    ‖waveCos r p * Real.exp (-s * energy ℓ p) * a p‖ ≤ |a p| := by
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
  refine mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_left (Real.exp_pos _).le
    (waveCos_le _ _)).trans (Real.exp_le_one_iff.mpr ?_))
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (energy_nonneg _ _)

def integrateHeat (ℓ : ℝ) (a : Wave → ℝ) (r : Site) (M : ℝ) :=
  ∫ s in Set.Ioc 0 M, heatSeries ℓ a r s

theorem integrated_heat_sum (ℓ : ℝ) (a : Wave → ℝ)
    (ha : Summable (fun p ↦ energy ℓ p * a p)) (r : Site) (hM : 0 ≤ M) :
    HasSum (fun p ↦ waveCos r p * (1 - Real.exp (-M * energy ℓ p)) * a p)
      (integrateHeat ℓ (fun p ↦ energy ℓ p * a p) r M) := by
  let d p := energy ℓ p * a p
  let F (p : Wave) (s : ℝ) := waveCos r p * Real.exp (-s * energy ℓ p) * d p
  have hc (p : Wave) : Continuous (F p) := by unfold F; fun_prop
  have he := ae_restrict_mem (μ := (volume : Measure ℝ))
    (measurableSet_Ioc (a := (0:ℝ)) (b := M))
  have ht : HasSum (fun p ↦ ∫ s in Set.Ioc 0 M, F p s)
      (integrateHeat ℓ d r M) := by
    refine hasSum_integral_of_dominated_convergence (F := F) (f := heatSeries ℓ d r)
      (fun p _ ↦ |d p|) (fun p ↦ (hc p).aestronglyMeasurable)
      (fun p ↦ he.mono fun s hs ↦ heat_dom ℓ d r p hs.1.le)
      (ae_of_all _ fun _ ↦ ha.abs) (integrable_const _) ?_
    exact he.mono fun s hs ↦ (ha.abs.of_norm_bounded
      (fun p ↦ heat_dom ℓ d r p hs.1.le)).hasSum
  refine ht.congr_fun fun p ↦ ?_
  rw [← heat_time hM,← integral_const_mul,← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  dsimp only [F,d]
  ring

theorem heat_meas (ℓ : ℝ) (a : Wave → ℝ) (r : Site) : Measurable (heatSeries ℓ a r) := by
  apply Measurable.tsum
  intro p
  fun_prop

theorem integrate_heat_limit {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {B : ι → Box} {ψ : (i : ι) → Amp (B i).N} {r : ι → Site} {L : ℝ}
    (h : ∀ i, Ground (B i) (ψ i)) (hl : ∀ᶠ i in l, 1 ≤ (B i).side)
    (hd : Tendsto (fun i ↦ (B i).density) l atTop)
    (hL : 0 ≤ L) (hc : ∀ᶠ i in l, ChordBound (B i).side (r i) L) (M : ℝ) :
    Tendsto (fun i ↦ integrateHeat (B i).side (kineticVariation (B i) (ψ i)) (r i) M)
      l (𝓝 0) := by
  let f (i : ι) := heatSeries (B i).side (kineticVariation (B i) (ψ i)) (r i)
  have he := ae_restrict_mem (μ := (volume : Measure ℝ))
    (measurableSet_Ioc (a := (0:ℝ)) (b := M))
  have hb : ∀ᶠ i in l, ∀ᵐ s ∂volume.restrict (Set.Ioc 0 M), ‖f i s‖ ≤ variationBound := by
    filter_upwards [hd.eventually (eventually_ge_atTop 1)] with i hi
    exact he.mono fun s hs ↦ (heat_norm (h i).summable_variation _ hs.1.le _).trans
      ((h i).bound_variation hi)
  have ht := tendsto_integral_filter_of_dominated_convergence (F := f) (f := fun _ ↦ 0)
    (fun _ ↦ variationBound) (Eventually.of_forall fun i ↦ (heat_meas _ _ _).aestronglyMeasurable)
    hb (integrable_const _) (he.mono fun s hs ↦ smoothed_characteristic h hl hd hL hc hs.1.le)
  rw [integral_zero] at ht
  exact ht

end CoulombBEC
