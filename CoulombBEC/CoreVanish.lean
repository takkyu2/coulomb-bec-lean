module

public import CoulombBEC.PointGraph

/-!
# A shrinking real-space core converges to zero at fixed box and particle number
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {ℓ R ε : ℝ}

theorem core_dom (hl : 0 < ℓ) (he : 0 < ε) (hr : ε ≤ R/2)
    (z : Site) : siteCore ℓ ε z ≤ siteCore ℓ R z := by
  by_cases hz : ε ≤ siteRadius ℓ z
  · simpa only [siteCore,radQuot,cut_zero he hz,zero_div] using siteCore_nn hl R z
  have hR : 0 < R := by linarith
  unfold siteCore radQuot
  rw [cut_one hR (radius_nn hl _) ((not_le.mp hz).le.trans hr)]
  exact div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right unitCore.le_one (radius_nn hl _)) (by positivity)

theorem core_vanish (hl : 0 < ℓ) (z : Site) :
    Tendsto (fun ε ↦ siteCore ℓ ε z) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  rcases (radius_nn hl z).eq_or_lt with hz|hz
  · exact Eventually.of_forall fun _ ↦ by simp [siteCore,radQuot,← hz]
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hz)] with ε he h
  simp [siteCore,radQuot,cut_zero (show 0 < ε from he) (show ε < siteRadius ℓ z from h).le]

theorem core_mean_vanish (hl : 0 < ℓ) :
    Tendsto (fun ε ↦ ∫ z, siteCore ℓ ε z) (𝓝[>] 0) (𝓝 0) := by
  have hu : 0 < ℓ/4 := by positivity
  have hv : ℓ/4 < ℓ/2 := by linarith
  have ht : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ ε < ℓ/4/2 :=
    Eventually.and self_mem_nhdsWithin (eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (by positivity : 0 < ℓ/4/2)))
  have hx := tendsto_integral_filter_of_dominated_convergence (F := fun ε ↦ siteCore ℓ ε)
    (f := fun _ ↦ 0) (siteCore ℓ (ℓ/4)) ?_ ?_ (siteCore_int hl hu hv)
    (ae_of_all _ (core_vanish hl))
  · rwa [integral_zero] at hx
  · exact ht.mono fun _ h ↦ (siteCore_int hl h.1 (by linarith [h.2])).aestronglyMeasurable
  exact ht.mono fun _ h ↦ ae_of_all _ fun z ↦ by
    rw [Real.norm_eq_abs,abs_of_nonneg (siteCore_nn hl _ _)]
    exact core_dom hl h.1 h.2.le z

theorem centered_vanish (hl : 0 < ℓ) (z : Site) :
    Tendsto (fun ε ↦ centeredCore ℓ ε z) (𝓝[>] 0) (𝓝 0) := by
  simpa only [centeredCore,sub_zero] using (core_vanish hl z).sub (core_mean_vanish hl)

theorem centered_dom (hl : 0 < ℓ) (he : 0 < ε) (hr : ε ≤ R/2) (hs : R < ℓ/2)
    (z : Site) : |centeredCore ℓ ε z| ≤ siteCore ℓ R z + ∫ x, siteCore ℓ R x := by
  have hp : 0 < R := by linarith
  have hx := integral_mono (siteCore_int hl he (by linarith)) (siteCore_int hl hp hs)
    (core_dom hl he hr)
  rw [centeredCore]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (siteCore_nn hl _ _),
    abs_of_nonneg (integral_nonneg (siteCore_nn hl ε))]
  exact add_le_add (core_dom hl he hr z) hx

end CoulombBEC
