module

public import CoulombBEC.Scale
public import CoulombBEC.Quantities
public import CoulombBEC.Spread

/-!
# Discrete Foldy energy and its coupling increments
-/

@[expose] public section
noncomputable section
open Real Finset

namespace CoulombBEC

def slope (g t : ℝ) := (t / dispersion g t - 1) / t / 4

def tangent (ℓ g : ℝ) := ∑' q, slope g (energy ℓ q)

variable {g t r ℓ : ℝ}

theorem dispersion_pos (hg : 0 < g) (t : ℝ) : 0 < dispersion g t := by
  unfold dispersion
  positivity

theorem dispersion_sq (hg : 0 ≤ g) (t : ℝ) : dispersion g t ^ 2 = g + t ^ 2 :=
  sq_sqrt (by positivity)

theorem dispersion_one (ℓ : ℝ) (q : Wave) :
    dispersion 1 (energy ℓ q) = peak ℓ q := by
  unfold dispersion
  rw [← peak_sq, Real.sqrt_sq (peak_pos ℓ q).le]

theorem dispersion_scale (hr : 0 < r) (t : ℝ) :
    dispersion (r ^ 4) t = r ^ 2 * dispersion 1 (t / r ^ 2) := by
  have hp := dispersion_pos (pow_pos hr 4) t
  have hp' := dispersion_pos one_pos (t / r ^ 2)
  apply (sq_eq_sq₀ hp.le (by positivity : 0 ≤ r ^ 2 * dispersion 1 (t / r ^ 2))).mp
  rw [dispersion_sq (by positivity), mul_pow, dispersion_sq zero_le_one]
  field_simp

theorem zeroPoint_scale (hr : 0 < r) (t : ℝ) :
    zeroPoint (r ^ 4) t = r ^ 2 * zeroPoint 1 (t / r ^ 2) := by
  by_cases ht : t = 0
  · simp [ht, zeroPoint]
  have hne : t / r ^ 2 ≠ 0 := div_ne_zero ht (pow_ne_zero _ hr.ne')
  rw [zeroPoint, zeroPoint, ite_eq_right ht, ite_eq_right hne, dispersion_scale hr]
  field_simp

theorem slope_scale (hr : 0 < r) (t : ℝ) :
    slope (r ^ 4) t = slope 1 (t / r ^ 2) / r ^ 2 := by
  by_cases ht : t = 0
  · simp [ht, slope]
  have hp := dispersion_pos one_pos (t / r ^ 2)
  rw [slope, slope, dispersion_scale hr]
  field_simp

theorem zeroPoint_formula (ht : 0 < t) :
    zeroPoint 1 t = -1 / (4 * t * (dispersion 1 t + t) ^ 2) := by
  have he := dispersion_pos one_pos t
  rw [zeroPoint, ite_eq_right ht.ne']
  field_simp
  linear_combination 4 * (2 * t * (dispersion 1 t + t) - 1) * dispersion_sq zero_le_one t

theorem slope_formula (ht : 0 < t) :
    slope 1 t = -1 / (4 * t * dispersion 1 t * (dispersion 1 t + t)) := by
  have he := dispersion_pos one_pos t
  rw [slope]
  field_simp
  linarith [dispersion_sq zero_le_one t]

theorem zeroPoint_zero (ht : 0 ≤ t) : zeroPoint 0 t = 0 := by
  simp [zeroPoint, dispersion, Real.sqrt_sq ht]

theorem foldy_zero (ℓ : ℝ) : foldy ℓ 0 = 0 := by
  simp [foldy, fun q ↦ zeroPoint_zero (energy_nonneg ℓ q)]

theorem lattice_envelope (hℓ : 0 < ℓ) :
    Summable (fun q ↦ 1 / (energy ℓ q * peak ℓ q)) ∧
    (∑' q, 1 / (energy ℓ q * peak ℓ q)) ≤ ℓ ^ 3 * shellConstant := by
  have h := uniform_profile hℓ envelope_dom
  rw [div_le_iff₀' (pow_pos hℓ 3)] at h
  refine ⟨(profile_hasSum hℓ envelope_dom).summable, h.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (show 972 * depletionConstant ≤ shellConstant by
    unfold shellConstant; linarith [depletionConstant_pos]) (pow_pos hℓ 3).le

theorem envelope_fees (ℓ : ℝ) (q : Wave) :
    |zeroPoint 1 (energy ℓ q)| ≤ 1 / (energy ℓ q * peak ℓ q) ∧
    |slope 1 (energy ℓ q)| ≤ 1 / (energy ℓ q * peak ℓ q) := by
  rcases (energy_nonneg ℓ q).eq_or_lt with ht | ht
  · simp [← ht, zeroPoint, slope]
  rw [zeroPoint_formula ht, slope_formula ht, dispersion_one]
  have he := peak_pos ℓ q
  have hh : 1 ≤ peak ℓ q := one_le_plasma _
  simp only [abs_div, abs_neg, abs_one, abs_of_pos (by positivity :
    0 < 4 * energy ℓ q * (peak ℓ q + energy ℓ q) ^ 2),
    abs_of_pos (by positivity : 0 < 4 * energy ℓ q * peak ℓ q * (peak ℓ q + energy ℓ q))]
  constructor
  · apply one_div_le_one_div_of_le (by positivity)
    have hle : peak ℓ q ≤ (peak ℓ q + energy ℓ q) ^ 2 := by
      nlinarith [sq_nonneg (energy ℓ q)]
    nlinarith [mul_le_mul_of_nonneg_left hle ht.le]
  apply one_div_le_one_div_of_le (by positivity)
  have hp : 1 ≤ 4 * (peak ℓ q + energy ℓ q) := by linarith
  linarith [mul_le_mul_of_nonneg_left hp (mul_pos ht he).le]

theorem zeroPoint_sum (hℓ : 0 < ℓ) : Summable (fun q ↦ zeroPoint 1 (energy ℓ q)) :=
  Summable.of_abs ((lattice_envelope hℓ).1.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun q ↦ (envelope_fees ℓ q).1))

theorem slope_sum (hℓ : 0 < ℓ) : Summable (fun q ↦ slope 1 (energy ℓ q)) :=
  Summable.of_abs ((lattice_envelope hℓ).1.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun q ↦ (envelope_fees ℓ q).2))

theorem zeroPoint_summable (hℓ : 0 < ℓ) (hr : 0 < r) :
    Summable (fun q ↦ zeroPoint (r ^ 4) (energy ℓ q)) := by
  simp_rw [zeroPoint_scale hr, ← energy_rescale ℓ hr]
  exact (zeroPoint_sum (mul_pos hr hℓ)).mul_left _

theorem slope_summable (hℓ : 0 < ℓ) (hr : 0 < r) :
    Summable (fun q ↦ slope (r ^ 4) (energy ℓ q)) := by
  simp_rw [slope_scale hr, ← energy_rescale ℓ hr]
  exact (slope_sum (mul_pos hr hℓ)).div_const _

theorem tangent_scale (ℓ : ℝ) (hr : 0 < r) :
    tangent ℓ (r ^ 4) = tangent (r * ℓ) 1 / r ^ 2 := by
  simp only [tangent, slope_scale hr, energy_rescale ℓ hr, tsum_div_const]

end CoulombBEC
