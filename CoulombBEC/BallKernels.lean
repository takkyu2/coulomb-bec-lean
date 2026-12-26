module

public import CoulombBEC.RadialTorus

/-!
# Exact local integrals through the inverse-square singularity
-/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set Real

namespace CoulombBEC

variable {ℓ R : ℝ}

def ballPower (R : ℝ) (k : ℕ) : ℝ → ℝ :=
  (Ioc 0 R).indicator fun r ↦ r^k / r^2

def ballKernel (ℓ R : ℝ) (k : ℕ) (z : Site) := ballPower R k (siteRadius ℓ z)
def ballMass (ℓ R : ℝ) (k : ℕ) := 4*π / ℓ^3 * (R^(k+1)/((k:ℝ)+1))

theorem ballKernel_nn (ℓ R : ℝ) (k : ℕ) (z : Site) : 0 ≤ ballKernel ℓ R k z :=
  Set.indicator_nonneg (s := Ioc 0 R) (fun _ hr ↦ div_nonneg (pow_nonneg hr.1.le _) (sq_nonneg _)) _

theorem ballMass_pos (hl : 0 < ℓ) (hr : 0 < R) (k : ℕ) : 0 < ballMass ℓ R k := by
  unfold ballMass
  positivity

theorem ballKernel_integral (hl : 0 < ℓ) (hr : 0 < R) (hs : R < ℓ/2) (k : ℕ) :
    (∫ z : Site, ballKernel ℓ R k z) = ballMass ℓ R k := by
  have hz (r) (h : ℓ/2 ≤ r) : ballPower R k r = 0 :=
    indicator_of_notMem (show r ∉ Ioc 0 R from fun h' ↦ (hs.trans_le h).not_ge h'.2) _
  have he (r : ℝ) : r^2 * ballPower R k r =
      (Ioc 0 R).indicator (fun t : ℝ ↦ t^k) r := by
    by_cases hh : r ∈ Ioc 0 R
    · rw [ballPower,indicator_of_mem hh,indicator_of_mem hh,
        mul_div_cancel₀ _ (pow_ne_zero 2 hh.1.ne')]
    · simp [ballPower,hh]
  unfold ballKernel ballMass
  rw [site_radial hl _ hz]
  simp_rw [he]
  rw [setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right (show Ioc 0 R ⊆ Ioi 0 from fun _ h ↦ h.1),
    ← intervalIntegral.integral_of_le hr.le,integral_pow]
  simp

theorem ballKernel_int (hl : 0 < ℓ) (hr : 0 < R) (hs : R < ℓ/2) (k : ℕ) :
    Integrable (ballKernel ℓ R k) volume :=
  Integrable.of_integral_ne_zero ((ballKernel_integral hl hr hs k).trans_ne
    (ballMass_pos hl hr k).ne')

theorem ballKernel_sq (ℓ R : ℝ) (z : Site) :
    ballKernel ℓ R 1 z ^ 2 = ballKernel ℓ R 0 z := by
  by_cases h : siteRadius ℓ z ∈ Ioc 0 R
  · simp only [ballKernel,ballPower,indicator_of_mem h,pow_one,pow_zero]
    have := h.1
    field_simp
  · simp [ballKernel,ballPower,h]

end CoulombBEC
