module

public import CoulombBEC.HeatSeries

/-!
# An integrable domination for the difference of the two kinetic distributions
-/

@[expose] public section
noncomputable section
open Finset Filter Topology ProbabilityTheory MeasureTheory

namespace CoulombBEC

variable {b : Box} {ψ : Amp b.N}

def kineticVariation (b : Box) (ψ : Amp b.N) (p : Wave) :=
  (energy b.side p * occupation ψ p - energy b.side p * reference b.side p) / b.volume

def variationBound := staticConstant / 4 + 972 * depletionConstant

theorem reference_kinetic_bound (b : Box) :
    (foldy b.side 1 - tangent b.side 1) / b.volume ≤ 972 * depletionConstant := by
  rw [← (kinetic_reference b.side_pos).tsum_eq]
  refine uniform_profile (F := fun x ↦ x^2 * bog x) b.side_pos (fun x ↦ ?_)
  rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (bog_nonneg _))]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    (bog_nonneg _)).trans (weighted_bog_le _)

theorem Ground.summable_variation (h : Ground b ψ) : Summable (kineticVariation b ψ) :=
  ((h.1.occupation_kinetic.sub (kinetic_reference b.side_pos)).div_const b.volume).summable

theorem Ground.bound_variation (h : Ground b ψ) (hd : 1 ≤ b.density) :
    (∑' p, |kineticVariation b ψ p|) ≤ variationBound := by
  have hs := (h.1.occupation_kinetic.add (kinetic_reference b.side_pos)).div_const b.volume
  have ht := (div_le_iff₀' b.vol_pos).mpr (uniform_kinetic h hd)
  refine le_trans (hasSum_le (fun p ↦ ?_) h.summable_variation.abs.hasSum hs) ?_
  · rw [kineticVariation,abs_div,abs_of_pos b.vol_pos]
    refine div_le_div_of_nonneg_right ((abs_sub _ _).trans_eq ?_) b.vol_pos.le
    rw [abs_of_nonneg (mul_nonneg (energy_nonneg _ _) (occupation_nonneg _ _)),
      abs_of_nonneg (mul_nonneg (energy_nonneg _ _) (reference_nonneg _ _))]
  rw [add_div]
  exact add_le_add ht (reference_kinetic_bound b)

theorem Ground.variation_phase (h : Ground b ψ) (r : Site) :
    phaseSeries (kineticVariation b ψ) r =
      (kineticCos b.side ψ r - referenceCos b.side r) / b.volume := by
  refine (HasSum.tsum_eq ?_)
  refine (((h.eigen.regular.kinetic_cos_sum r).sub
    (reference_cos_sum b.side_pos r)).div_const b.volume).congr_fun fun p ↦ ?_
  unfold kineticVariation
  ring

end CoulombBEC
