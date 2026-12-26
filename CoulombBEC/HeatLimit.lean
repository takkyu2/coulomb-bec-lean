module

public import CoulombBEC.KineticVariation

/-!
# Heat smoothing of the signed kinetic error at fixed scale
-/

@[expose] public section
noncomputable section
open Finset Filter Topology ProbabilityTheory MeasureTheory

namespace CoulombBEC

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {B : ι → Box} {ψ : (i : ι) → Amp (B i).N} {r : ι → Site} {L s : ℝ}

theorem smoothed_characteristic (h : ∀ i, Ground (B i) (ψ i))
    (hl : ∀ᶠ i in l, 1 ≤ (B i).side) (hd : Tendsto (fun i ↦ (B i).density) l atTop)
    (hL : 0 ≤ L) (hc : ∀ᶠ i in l, ChordBound (B i).side (r i) L) (hs : 0 ≤ s) :
    Tendsto (fun i ↦ heatSeries (B i).side (kineticVariation (B i) (ψ i)) (r i) s)
      l (𝓝 0) := by
  let f (i : ι) (x : Space) := phaseSeries (kineticVariation (B i) (ψ i))
    (heatShift (B i).side s (r i) x)
  have hf (i : ι) : Continuous (f i) := phase_heat_cont (h i).summable_variation _ _ _
  have hh (x : Space) : Tendsto (fun i ↦ f i x) l (𝓝 0) := by
    simp only [f,(h _).variation_phase]
    refine characteristic_limit h hl hd
      (show 0 ≤ 2*(L + ‖Real.sqrt (2*s) • x‖^2) by positivity) ?_
    exact hc.mono fun i hi ↦ hi.add (shiftBy_chord _ _)
  have hb : ∀ᶠ i in l, ∀ᵐ x ∂stdGaussian Space, ‖f i x‖ ≤ variationBound := by
    filter_upwards [hd.eventually (eventually_ge_atTop 1)] with i hi
    exact ae_of_all _ fun x ↦ (phase_norm (h i).summable_variation _).trans
      ((h i).bound_variation hi)
  have ht := tendsto_integral_filter_of_dominated_convergence (F := f) (f := fun _ ↦ 0)
    (fun _ ↦ variationBound) (Eventually.of_forall fun i ↦ (hf i).aestronglyMeasurable)
    hb (integrable_const _) (ae_of_all _ hh)
  rw [integral_zero] at ht
  exact ht.congr' (Eventually.of_forall fun i ↦
    (heat_representation (h i).summable_variation _ hs _).symm)

end CoulombBEC
