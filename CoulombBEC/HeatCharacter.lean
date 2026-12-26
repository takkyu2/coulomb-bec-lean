module

public import CoulombBEC.CharacteristicLimit

/-!
# Periodized Gaussian shifts on the Fourier lattice, with the exact finite-volume multiplier
-/

@[expose] public section
noncomputable section
open Finset ProbabilityTheory MeasureTheory

namespace CoulombBEC

variable {ℓ s t L : ℝ} {r : Site}

def shiftBy (ℓ : ℝ) (x : Space) : Site :=
  fun a ↦ ((x a / ℓ : ℝ) : UnitAddCircle)

theorem shiftBy_phase (p : Wave) (x : Space) (ℓ : ℝ) :
    waveFn p (shiftBy ℓ x) =
      Complex.exp ((inner ℝ x (point (mesh ℓ) p) : ℂ) * Complex.I) := by
  rw [wave_product,PiLp.inner_apply]
  simp only [shiftBy,fourier_coe_apply,Real.inner_apply,point,WithLp.ofLp_toLp]
  rw [← Complex.exp_sum,Complex.ofReal_sum,sum_mul]
  congr 1
  refine sum_congr rfl fun a _ ↦ ?_
  unfold mesh
  push_cast
  ring

theorem shiftBy_chord (ℓ : ℝ) (x : Space) : ChordBound ℓ (shiftBy ℓ x) (‖x‖^2) := by
  intro p
  rw [shiftBy_phase,mul_comm _ Complex.I,Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs,sq_abs,energy,radius,← mul_pow]
  apply sq_le_sq.mpr
  rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2),abs_of_nonneg (by positivity : 0 ≤ ‖x‖ * ‖point (mesh ℓ) p‖)]
  have hs := Real.abs_sin_le_abs (x := inner ℝ x (point (mesh ℓ) p) / 2)
  rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hs
  linarith only [hs,abs_real_inner_le_norm x (point (mesh ℓ) p)]

theorem ChordBound.add {z : Site} (hr : ChordBound ℓ r s) (hz : ChordBound ℓ z t) :
    ChordBound ℓ (r+z) (2*(s+t)) := by
  intro p
  have hh := norm_add_le ((waveFn p r-1)*waveFn p z) (waveFn p z-1)
  rw [show (waveFn p r-1)*waveFn p z + (waveFn p z-1) = waveFn p (r+z)-1 by
        rw [wave_translate];ring,norm_mul,wave_norm,mul_one] at hh
  refine (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans ((sq_sum_bound _ _).trans ?_)
  rw [mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (hr p) (hz p)) zero_le_two

theorem gaussian_phase (ℓ : ℝ) (hs : 0 ≤ s) (p : Wave) :
    (∫ x : Space, waveFn p (shiftBy ℓ (Real.sqrt (2*s) • x)) ∂stdGaussian Space) =
      (Real.exp (-s * energy ℓ p) : ℂ) := by
  have he := charFun_stdGaussian (Real.sqrt (2*s) • point (mesh ℓ) p)
  rw [charFun_apply,norm_smul,Real.norm_eq_abs,Complex.ofReal_mul,mul_pow,
    ← Complex.ofReal_pow, sq_abs,Real.sq_sqrt (by positivity)] at he
  simp_rw [shiftBy_phase,real_inner_smul_left]
  simp_rw [real_inner_smul_right] at he
  rw [he,Complex.ofReal_exp,energy,radius]
  push_cast
  congr 1
  ring

def heatShift (ℓ s : ℝ) (r : Site) (x : Space) :=
  r + shiftBy ℓ (Real.sqrt (2*s) • x)

theorem heat_cont (ℓ s : ℝ) (r : Site) (p : Wave) :
    Continuous (fun x ↦ waveFn p (heatShift ℓ s r x)) := by
  simp_rw [heatShift,wave_translate,shiftBy_phase]
  fun_prop

theorem gaussian_cosine (ℓ : ℝ) (hs : 0 ≤ s) (r : Site) (p : Wave) :
    (∫ x : Space, waveCos (heatShift ℓ s r x) p ∂stdGaussian Space) =
      waveCos r p * Real.exp (-s * energy ℓ p) := by
  have hh : Integrable (fun x ↦ waveFn p (heatShift ℓ s r x)) (stdGaussian Space) := by
    apply Integrable.mono' (integrable_const (1:ℝ)) (heat_cont ℓ s r p).aestronglyMeasurable
    filter_upwards with x
    simp
  simp_rw [waveCos_eq]
  change (∫ x, RCLike.re (waveFn p (heatShift ℓ s r x)) ∂stdGaussian Space) = _
  rw [integral_re hh]
  simp only [heatShift,wave_translate,integral_const_mul,gaussian_phase ℓ hs]
  change (waveFn p r * ((Real.exp (-s * energy ℓ p) : ℝ) : ℂ)).re = _
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

end CoulombBEC
