module

public import CoulombBEC.BallKernels

/-!
# First and second moments of the inverse-square kernel away from collisions
-/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set Real

namespace CoulombBEC

variable {ℓ R δ : ℝ}

def annPower (δ R : ℝ) (k : ℕ) : ℝ → ℝ := (Ioc δ R).indicator fun r ↦ (r^k)⁻¹

def annKernel (ℓ δ R : ℝ) (z : Site) := annPower δ R 2 (siteRadius ℓ z)

theorem annKernel_nn (ℓ δ R : ℝ) (z : Site) : 0 ≤ annKernel ℓ δ R z :=
  Set.indicator_nonneg (s := Ioc δ R) (fun r _ ↦ inv_nonneg.mpr (sq_nonneg r)) _

theorem annKernel_sq (ℓ δ R : ℝ) (z : Site) :
    annKernel ℓ δ R z ^ 2 = annPower δ R 4 (siteRadius ℓ z) := by
  by_cases h : siteRadius ℓ z ∈ Ioc δ R
  · simp only [annPower,annKernel,indicator_of_mem h,inv_pow,← pow_mul]
  · simp [annPower,annKernel,h]

theorem annKernel_integral (hl : 0 < ℓ) (hδ : 0 < δ) (hr : δ < R) (hs : R < ℓ/2) :
    (∫ z, annKernel ℓ δ R z) = 4*π / ℓ^3 * (R-δ) := by
  have hz (r) (h : ℓ/2 ≤ r) : annPower δ R 2 r = 0 :=
    indicator_of_notMem (show r ∉ Ioc δ R from fun h' ↦ (hs.trans_le h).not_ge h'.2) _
  have he (r : ℝ) : r^2 * annPower δ R 2 r =
      (Ioc δ R).indicator (fun _ ↦ (1:ℝ)) r := by
    by_cases hh : r ∈ Ioc δ R
    · rw [annPower,indicator_of_mem hh,indicator_of_mem hh,
        mul_inv_cancel₀ (pow_ne_zero _ (hδ.trans hh.1).ne')]
    · simp [annPower,hh]
  unfold annKernel
  rw [site_radial hl _ hz]
  simp_rw [he]
  rw [setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right (show Ioc δ R ⊆ Ioi 0 from fun _ h ↦ hδ.trans h.1),
    ← intervalIntegral.integral_of_le hr.le,intervalIntegral.integral_const]
  simp

theorem inv_sq_integral (hδ : 0 < δ) (hr : δ < R) :
    (∫ r in Ioc δ R, (r^2)⁻¹) = δ⁻¹ - R⁻¹ := by
  have hp (r) (h : r ∈ uIcc δ R) : 0 < r := by
    rw [uIcc_of_le hr.le] at h
    exact hδ.trans_le h.1
  have hd (r) (h : r ∈ uIcc δ R) : HasDerivAt (fun t : ℝ ↦ -t⁻¹) ((r^2)⁻¹) r := by
    convert ((hasDerivAt_id' r).inv (hp r h).ne').neg using 1
    ring
  have hi : IntervalIntegrable (fun t : ℝ ↦ (t^2)⁻¹) volume δ R :=
    ((continuousOn_id.pow 2).inv₀ (fun r h ↦ pow_ne_zero 2 (hp r h).ne')).intervalIntegrable
  rw [← intervalIntegral.integral_of_le hr.le,intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  ring

theorem annKernel_second (hl : 0 < ℓ) (hδ : 0 < δ) (hr : δ < R) (hs : R < ℓ/2) :
    (∫ z, annKernel ℓ δ R z ^ 2) = 4*π / ℓ^3 * (δ⁻¹-R⁻¹) := by
  have hz (r) (h : ℓ/2 ≤ r) : annPower δ R 4 r = 0 :=
    indicator_of_notMem (show r ∉ Ioc δ R from fun h' ↦ (hs.trans_le h).not_ge h'.2) _
  have he (r : ℝ) : r^2 * annPower δ R 4 r =
      (Ioc δ R).indicator (fun t ↦ (t^2)⁻¹) r := by
    by_cases hh : r ∈ Ioc δ R
    · rw [annPower,indicator_of_mem hh,indicator_of_mem hh]
      have := hδ.trans hh.1
      field_simp
    · simp [annPower,hh]
  simp_rw [annKernel_sq]
  rw [site_radial hl _ hz]
  simp_rw [he]
  rw [setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right (show Ioc δ R ⊆ Ioi 0 from fun _ h ↦ hδ.trans h.1),
    inv_sq_integral hδ hr]

end CoulombBEC
