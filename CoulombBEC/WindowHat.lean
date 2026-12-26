module

public import CoulombBEC.SiteRadius
public import CoulombBEC.Slab

/-!
# Low modes of a localized probability window on the position torus
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

def windowHat (μ : Measure Site) (k : Wave) := ∫ z, waveFn k z ∂μ

def gridLine (n : ℕ) (i : Fin 3) (r : ℕ) : Site :=
  Pi.single i ((r / (n:ℝ) : ℝ) : UnitAddCircle)

def slabOffset (n : ℕ) (i : Fin 3) (r : ℕ) : Site :=
  gridLine n i r + gridLine n 0 (slabStart n)

theorem gridLine_phase (n : ℕ) (i : Fin 3) (r : ℕ) (k : Wave) :
    waveFn k (gridLine n i r) =
      Complex.exp (((stepAngle n k i * r : ℝ) : ℂ) * Complex.I) := by
  rw [wave_product,prod_eq_single i]
  · rw [gridLine,Pi.single_eq_same,fourier_coe_apply,stepAngle]
    congr 1
    push_cast
    ring
  · intro j _ hj
    simp [gridLine,Pi.single_eq_of_ne hj,fourier_apply]
  simp

theorem slab_phase (n : ℕ) (i : Fin 3) (r : ℕ) (k : Wave) :
    (waveFn k (slabOffset n i r)).re =
      Real.cos (stepAngle n k i * r + stepAngle n k 0 * slabStart n) := by
  rw [slabOffset,wave_translate,gridLine_phase,gridLine_phase,← Complex.exp_add,← add_mul,
    ← Complex.ofReal_add,Complex.exp_ofReal_mul_I_re]

variable {ℓ W u : ℝ} {μ : Measure Site} [IsProbabilityMeasure μ]

theorem windowHat_lower (hl : 0 < ℓ) (hw : ∀ᵐ z ∂μ, siteRadius ℓ z ≤ W)
    (hu : 0 < u) (hs : W*u ≤ 1/2) {k : Wave} (hk : energy ℓ k < u^2) :
    1/2 ≤ ‖windowHat μ k‖ := by
  have h : Integrable (fun z ↦ waveFn k z) μ := (waveFn k).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have ha : ‖windowHat μ k - 1‖ ≤ 1/2 := by
    rw [windowHat, ← show (∫ _z : Site, (1:ℂ) ∂μ) = 1 by simp,
      ← integral_sub h (integrable_const _)]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_ae (h.sub (integrable_const _)).norm
      (integrable_const (1/2:ℝ)) ?_).trans_eq (by simp)
    filter_upwards [hw] with z hz
    have hc := shiftBy_chord ℓ (siteLift ℓ z) k
    rw [lift_shift hl,lift_norm hl] at hc
    have hn := radius_nn hl z
    have hx := hc.trans (mul_le_mul (pow_le_pow_left₀ hn hz 2) hk.le (energy_nonneg _ _) (sq_nonneg _))
    rw [← mul_pow] at hx
    have hb := hx.trans (pow_le_pow_left₀ (mul_nonneg (hn.trans hz) hu.le) hs 2)
    change ‖waveFn k z - 1‖ ≤ 1/2
    nlinarith only [hb]
  have ht := norm_sub_norm_le (1:ℂ) (windowHat μ k)
  rw [norm_one,norm_sub_rev] at ht
  linarith

theorem low_component (hl : 0 < ℓ) {n : ℕ} (hu : u ≤ n * mesh ℓ)
    {k : Wave} (hk : energy ℓ k < u^2) (i : Fin 3) (hu' : 0 < u) :
    |k i| < (n : ℤ) := by
  have hh := point_coord (mesh ℓ) k i
  rw [abs_mul,abs_of_pos (mesh_pos hl)] at hh
  have hr : radius ℓ k < u := by
    change radius ℓ k ^ 2 < u^2 at hk
    nlinarith only [hk,hu',radius_nonneg ℓ k]
  have he := (mul_lt_mul_iff_left₀ (mesh_pos hl)).mp (hh.trans_lt (hr.trans_le hu))
  exact_mod_cast he

end CoulombBEC
