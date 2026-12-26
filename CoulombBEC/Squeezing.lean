module

public import CoulombBEC.Rayleigh
public import CoulombBEC.Difference

/-!
# Plasma-optimal pair amplitudes in a discrete annulus
-/

@[expose] public section
noncomputable section
open Real Finset

namespace CoulombBEC

variable {ℓ u R : ℝ} {p : Wave}

def squeeze (ℓ : ℝ) (p : Wave) :=
  (peak ℓ p - energy ℓ p) / (peak ℓ p + energy ℓ p)

theorem peak_large (ℓ : ℝ) (p : Wave) : energy ℓ p < peak ℓ p := plasma_gt_sq _

theorem peak_identity (ℓ : ℝ) (p : Wave) :
    (peak ℓ p - energy ℓ p) * (peak ℓ p + energy ℓ p) = 1 := plasma_factor _

theorem squeeze_pos (ℓ : ℝ) (p : Wave) : 0 < squeeze ℓ p :=
  div_pos (sub_pos.mpr (peak_large _ _)) (add_pos_of_pos_of_nonneg
    (peak_pos _ _) (energy_nonneg _ _))

theorem squeeze_lt (ht : 0 < energy ℓ p) : squeeze ℓ p < 1 := by
  have := peak_pos ℓ p
  rw [squeeze, div_lt_one (by positivity)]
  linarith

theorem squeeze_le (ℓ : ℝ) (p : Wave) : squeeze ℓ p ≤ 1 / peak ℓ p := by
  have he := peak_pos ℓ p
  have ht := energy_nonneg ℓ p
  have hh : 1 ≤ peak ℓ p := one_le_plasma _
  have hw : peak ℓ p - energy ℓ p ≤ 1 / peak ℓ p := plasma_diff_le _
  rw [squeeze]
  exact (div_le_self (sub_nonneg.mpr (peak_large _ _).le) (by linarith)).trans hw

theorem squeeze_denom (ℓ : ℝ) (p : Wave) :
    1 - squeeze ℓ p ^ 2 = 4 * energy ℓ p * peak ℓ p / (peak ℓ p + energy ℓ p) ^ 2 := by
  have he := peak_pos ℓ p
  have ht := energy_nonneg ℓ p
  rw [squeeze]
  field_simp
  ring

def annulus (hℓ : 0 < ℓ) (u R : ℝ) :=
  ((energy_sublevel_finite hℓ (R ^ 2)).subset
    (show {q | u ^ 2 ≤ energy ℓ q ∧ energy ℓ q < R ^ 2} ⊆ _ from
      fun _ h ↦ h.2.le)).toFinset

@[simp] theorem mem_annulus (hℓ : 0 < ℓ) (u R : ℝ) (p : Wave) :
    p ∈ annulus hℓ u R ↔ u ^ 2 ≤ energy ℓ p ∧ energy ℓ p < R ^ 2 := by
  simp [annulus]

def polar (hℓ : 0 < ℓ) (hu : 0 < u) (R : ℝ) : Band where
  modes := annulus hℓ u R
  nonzero := by
    intro p hp h
    have ht := (mem_annulus hℓ u R p).mp hp
    subst p
    rw [energy_zero] at ht
    exact (sq_pos_of_pos hu).not_ge ht.1
  symm := by simp
  z := fun p ↦ if p ∈ annulus hℓ u R then squeeze ℓ p else 0
  even := by simp [squeeze]
  nonneg := by intro p; split; exact (squeeze_pos _ _).le; exact le_rfl
  small := by
    intro p
    split
    · rename_i h
      exact squeeze_lt ((sq_pos_of_pos hu).trans_le ((mem_annulus hℓ u R p).mp h).1)
    exact zero_lt_one
  off := fun _ h ↦ ite_eq_right h

variable {hℓ : 0 < ℓ} {hu : 0 < u}

@[simp] theorem mem_polar : p ∈ (polar hℓ hu R).modes ↔
    u ^ 2 ≤ energy ℓ p ∧ energy ℓ p < R ^ 2 := mem_annulus hℓ u R p

theorem polar_z (hp : p ∈ (polar hℓ hu R).modes) :
    (polar hℓ hu R).z p = squeeze ℓ p := ite_eq_left hp

theorem polar_mean (hp : p ∈ (polar hℓ hu R).modes) :
    (polar hℓ hu R).mean p = reference ℓ p := by
  rw [Band.mean, polar_z hp, squeeze_denom, squeeze]
  have ht := energy_pos hℓ ((polar hℓ hu R).nonzero p hp)
  have he := peak_pos ℓ p
  change _ = (peak ℓ p - energy ℓ p) ^ 2 / (4 * energy ℓ p * peak ℓ p)
  field_simp

theorem polar_anomalous (hp : p ∈ (polar hℓ hu R).modes) :
    (polar hℓ hu R).anomalous p = 1 / (4 * energy ℓ p * peak ℓ p) := by
  rw [Band.anomalous, polar_z hp, squeeze_denom, squeeze]
  have ht := energy_pos hℓ ((polar hℓ hu R).nonzero p hp)
  have he := peak_pos ℓ p
  field_simp
  exact peak_identity ℓ p

theorem polar_fee (hp : p ∈ (polar hℓ hu R).modes) :
    (polar hℓ hu R).fee ℓ p = zeroPoint 1 (energy ℓ p) := by
  have ht := energy_pos hℓ ((polar hℓ hu R).nonzero p hp)
  have he := peak_pos ℓ p
  have hr : radius ℓ p ≠ 0 := by intro h; simp [energy,h] at ht
  rw [Band.fee, polar_mean hp, polar_z hp, zeroPoint, ite_eq_right ht.ne', dispersion_one]
  have h1 : energy ℓ p * reference ℓ p = (peak ℓ p - energy ℓ p) / 2 - 1 / (4 * peak ℓ p) :=
    radial_bog hr
  rw [h1,squeeze,green]
  rw [show reference ℓ p = (peak ℓ p - energy ℓ p) ^ 2 / (4 * energy ℓ p * peak ℓ p) from rfl]
  field_simp
  ring

end CoulombBEC
