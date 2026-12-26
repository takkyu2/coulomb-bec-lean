module

public import CoulombBEC.HeatCharacter

/-!
# Integrating a finite-variation lattice transform against the Gaussian law
-/

@[expose] public section
noncomputable section
open Finset Filter Topology ProbabilityTheory MeasureTheory

namespace CoulombBEC

variable {a : Wave → ℝ} {ℓ s : ℝ}

def phaseSeries (a : Wave → ℝ) (r : Site) := ∑' p, waveCos r p * a p

def heatSeries (ℓ : ℝ) (a : Wave → ℝ) (r : Site) (s : ℝ) :=
  ∑' p, waveCos r p * Real.exp (-s * energy ℓ p) * a p

theorem phase_dom (a : Wave → ℝ) (r : Site) (p : Wave) :
    ‖waveCos r p * a p‖ ≤ |a p| := by
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (waveCos_le r p)

theorem phase_norm (ha : Summable a) (r : Site) :
    ‖phaseSeries a r‖ ≤ ∑' p, |a p| :=
  (norm_tsum_le_tsum_norm (ha.abs.of_norm_bounded (phase_dom a r)).norm).trans
    (((ha.abs.of_norm_bounded (phase_dom a r)).norm).tsum_le_tsum (phase_dom a r) ha.abs)

theorem phase_heat_cont (ha : Summable a) (ℓ s : ℝ) (r : Site) :
    Continuous (fun x ↦ phaseSeries a (heatShift ℓ s r x)) := by
  refine continuous_tsum (fun p ↦ ?_) ha.abs (fun p x ↦ phase_dom a _ p)
  simp_rw [waveCos_eq]
  exact (Complex.continuous_re.comp (heat_cont ℓ s r p)).mul continuous_const

theorem heat_representation (ha : Summable a) (ℓ : ℝ) (hs : 0 ≤ s) (r : Site) :
    heatSeries ℓ a r s =
      ∫ x, phaseSeries a (heatShift ℓ s r x) ∂stdGaussian Space := by
  let f (p : Wave) (x : Space) := waveCos (heatShift ℓ s r x) p * a p
  have hf (p : Wave) : Integrable (f p) (stdGaussian Space) := by
    have hc : Continuous (f p) := by
      simp only [f,waveCos_eq]
      exact (Complex.continuous_re.comp (heat_cont ℓ s r p)).mul continuous_const
    exact (integrable_const |a p|).mono' hc.aestronglyMeasurable
      (ae_of_all _ fun x ↦ phase_dom a _ p)
  have hh : Summable (fun p ↦ ∫ x, ‖f p x‖ ∂stdGaussian Space) := by
    refine ha.abs.of_nonneg_of_le (fun p ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun p ↦ ?_
    exact (integral_mono (hf p).norm (integrable_const |a p|)
      (fun x ↦ phase_dom a (heatShift ℓ s r x) p)).trans_eq (by simp)
  refine Eq.trans ?_ (integral_tsum_of_summable_integral_norm hf hh)
  exact tsum_congr fun p ↦ by simp [integral_mul_const,gaussian_cosine ℓ hs]

theorem heat_norm (ha : Summable a) (ℓ : ℝ) (hs : 0 ≤ s) (r : Site) :
    ‖heatSeries ℓ a r s‖ ≤ ∑' p, |a p| := by
  rw [heat_representation ha ℓ hs]
  exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun _ ↦ phase_norm ha _)).trans_eq
    (by simp)

end CoulombBEC
