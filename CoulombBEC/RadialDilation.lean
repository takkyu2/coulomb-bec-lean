module

public import CoulombBEC.ProfileControl

/-!
# Physical dilation and its exact effect on the Coulomb transform
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real
open scoped ContDiff

def stretchProfile (R : ℝ) (f : ℝ → ℝ) (r : ℝ) := f (R⁻¹ * r)

variable {f : ℝ → ℝ} {R : ℝ}

theorem FlatCore.stretch (hf : FlatCore f) (hR : 0 < R) :
    FlatCore (stretchProfile R f) := by
  constructor
  · constructor
    · exact hf.smooth.comp (contDiff_const.mul contDiff_id)
    · exact hf.compact.comp_homeomorph (Homeomorph.mulLeft₀ R⁻¹ (by positivity))
  · have ht : Tendsto (fun r ↦ R⁻¹ * r) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun r ↦ R⁻¹ * r) by fun_prop).tendsto 0
    exact hf.flat.comp_tendsto ht

theorem CoreRegular.stretch_first (hf : CoreRegular f) (R : ℝ) :
    deriv (stretchProfile R f) = fun r ↦ deriv f (R⁻¹ * r) * R⁻¹ := by
  funext r
  have h := (hf.diff (R⁻¹ * r)).comp r ((hasDerivAt_id' r).const_mul R⁻¹)
  rw [mul_one] at h
  exact h.deriv

theorem CoreRegular.stretch_second (hf : CoreRegular f) (R : ℝ) :
    deriv (deriv (stretchProfile R f)) =
      fun r ↦ deriv (deriv f) (R⁻¹ * r) * R⁻¹ * R⁻¹ := by
  rw [hf.stretch_first]
  funext r
  have h := (hf.next.diff (R⁻¹ * r)).comp r ((hasDerivAt_id' r).const_mul R⁻¹)
  rw [mul_one] at h
  exact (h.mul_const R⁻¹).deriv

theorem stretch_transform (hR : 0 < R) (f : ℝ → ℝ) (k : Space) :
    radTransform (stretchProfile R f) k = R^2 * radTransform f (R • k) := by
  let F := fun x : Space ↦ cos (inner ℝ x k) * radQuot (stretchProfile R f) ‖x‖
  have he (x : Space) :
      F (R • x) = cos (inner ℝ x (R • k)) * radQuot f ‖x‖ / R := by
    unfold F radQuot stretchProfile
    rw [real_inner_smul_left,real_inner_smul_right,norm_smul,norm_of_nonneg hR.le,
      inv_mul_cancel_left₀ hR.ne']
    ring
  have h := Measure.integral_comp_smul_of_nonneg volume F R (hR := hR.le)
  simp_rw [he] at h
  rw [integral_div] at h
  simp only [Space,finrank_euclideanSpace,Fintype.card_fin,smul_eq_mul] at h
  change radTransform f (R • k) / R = (R^3)⁻¹ * radTransform (stretchProfile R f) k at h
  field_simp at h
  linarith only [h]

theorem CoreRegular.stretch_laplace (hf : CoreRegular f) (hR : 0 < R) (k : Space) :
    radTransform (deriv (deriv (stretchProfile R f))) k =
      radTransform (deriv (deriv f)) (R • k) := by
  rw [hf.stretch_second]
  have h (g : ℝ → ℝ) : radTransform (fun r ↦ g r * R⁻¹) k =
      radTransform g k * R⁻¹ := by
    simp only [radTransform,radQuot,← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with x
    ring
  rw [h,h]
  change radTransform (stretchProfile R (deriv (deriv f))) k * R⁻¹ * R⁻¹ = _
  rw [stretch_transform hR]
  field_simp

end CoulombBEC
