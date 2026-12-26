module

public import CoulombBEC.CharacteristicSignal

/-!
# Removing the lattice cutoff in the kinetic characteristic function
-/

@[expose] public section
noncomputable section
open Filter Topology Finset

namespace CoulombBEC

variable {b : Box} {ψ : Amp b.N} {P ℓ : ℝ} {p : Wave} {t : Finset Wave}

def referenceCos (ℓ : ℝ) (r : Site) := ∑' q, waveCos r q * (energy ℓ q * reference ℓ q)

theorem reference_cos_sum (hl : 0 < ℓ) (r : Site) :
    HasSum (fun q ↦ waveCos r q * (energy ℓ q * reference ℓ q)) (referenceCos ℓ r) := by
  refine Summable.hasSum ((kinetic_reference hl).summable.of_norm_bounded fun q ↦ ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg
    (mul_nonneg (energy_nonneg _ _) (reference_nonneg _ _))]
  exact mul_le_of_le_one_left (mul_nonneg (energy_nonneg _ _) (reference_nonneg _ _))
    (waveCos_le r q)

theorem reference_cos_tail (b : Box) (hP : 0 < P) (r : Site) :
    |referenceCos b.side r -
      ∑ p ∈ activeModes b P, waveCos r p * (energy b.side p * reference b.side p)| ≤
      b.volume * (shellConstant/P^3) := by
  let t := activeModes b P
  let a p := energy b.side p * reference b.side p
  have hh := ((reference_cos_sum b.side_pos r).sub_const
    (∑ p ∈ t, waveCos r p * a p)).abs
  have hv := (kinetic_reference b.side_pos).sub_const (targetK b t)
  refine (le_of_tendsto_of_tendsto hh hv ?_).trans (sub_le_iff_le_add'.mpr (kinetic_cut b hP))
  filter_upwards [Filter.eventually_ge_atTop t] with s hs
  change |(∑ p ∈ s, waveCos r p * a p) - ∑ p ∈ t, waveCos r p * a p| ≤
    (∑ p ∈ s, a p) - ∑ p ∈ t, a p
  rw [← sum_sdiff_eq_sub hs,← sum_sdiff_eq_sub hs]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ ↦ ?_)
  have hp := mul_nonneg (energy_nonneg b.side p) (reference_nonneg b.side p)
  rw [abs_mul,abs_of_nonneg (show 0 ≤ a p from hp)]
  exact mul_le_of_le_one_left hp (waveCos_le _ _)

theorem signal_cost (b : Box) (ψ : Amp b.N) (r : Site) (hp : p ≠ 0)
    (hu : energy b.side p ≤ P^2) :
    |cosinePart r (screening b.side) p * energy b.side p * (1 - structureFactor p ψ) -
      2 * (waveCos r p * (energy b.side p * reference b.side p))| ≤
      P^2 * |excess b ψ p| := by
  have ht := energy_pos b.side_pos hp
  have he : structureFactor p ψ - targetS b.side p = energy b.side p * excess b ψ p := by
    rw [excess,mul_div_cancel₀ _ ht.ne']
  rw [cosinePart,← waveCos,mul_left_comm 2,← drift_signal b.side_pos hp,
    mul_assoc (waveCos r p),mul_assoc (waveCos r p),← mul_sub,← mul_sub,
    sub_sub_sub_cancel_left,← neg_sub (structureFactor p ψ),he,abs_mul,abs_mul,abs_neg,
    abs_mul,abs_mul,abs_of_pos ht,abs_of_pos (screening_pos b.side_pos hp)]
  refine (mul_le_of_le_one_left (by have := screening_pos b.side_pos hp; positivity)
    (waveCos_le _ _)).trans ?_
  exact (mul_le_of_le_one_left (by positivity)
    (screening_small b.side_pos hp)).trans (mul_le_mul_of_nonneg_right hu (abs_nonneg _))

theorem Ground.cos_reference (h : Ground b ψ) (hP : 0 < P) (r : Site) :
    |kineticSignal b (activeModes b P) (screening b.side) ψ r -
      2 * referenceCos b.side r| ≤
      b.volume * (P^2 * chargeError b ψ + 2 * shellConstant / P^3) := by
  let t := activeModes b P
  let u p := waveCos r p * (energy b.side p * reference b.side p)
  have ht : |kineticSignal b t (screening b.side) ψ r - 2 * ∑ p ∈ t, u p| ≤
      P^2 * (b.volume * chargeError b ψ) := by
    rw [kineticSignal,mul_sum,← sum_sub_distrib,chargeError,mul_div_cancel₀ _ b.vol_pos.ne']
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      ((excess_sum h).summable.abs.sum_le_tsum t fun _ _ ↦ abs_nonneg _) (sq_nonneg P))
    rw [mul_sum]
    exact sum_le_sum fun p hp ↦ signal_cost b ψ r ((active_mem b P p).mp hp).1
      ((active_mem b P p).mp hp).2
  have hu : |2 * (∑ p ∈ t, u p) - 2 * referenceCos b.side r| ≤
      2 * (b.volume * (shellConstant / P^3)) := by
    rw [← mul_sub,abs_mul,abs_of_pos two_pos,abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (reference_cos_tail b hP r) zero_le_two
  exact (abs_sub_le _ _ _).trans ((add_le_add ht hu).trans_eq (by ring))

end CoulombBEC
