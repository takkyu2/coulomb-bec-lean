module

public import CoulombBEC.SmearingProfile
public import CoulombBEC.PointGraph
public import CoulombBEC.WeightComposition

/-!
# Scaled potential loss and positive probability density in physical units
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real
open scoped ContDiff
variable {ℓ R r : ℝ}

def smearAt (R : ℝ) := stretchProfile R smearProfile
def lossRad (R r : ℝ) := radQuot (smearAt R) r / (4*π)
def lossKernel (ℓ R : ℝ) (z : Site) := lossRad R (siteRadius ℓ z)
def cloudHeight (R : ℝ) := (4 * π * smearMass * R^3)⁻¹
def smearRad (R r : ℝ) := cloudHeight R * cutProfile R r^2
def smearKernel (ℓ R : ℝ) (z : Site) := smearRad R (siteRadius ℓ z)

theorem smear_charge (hr : 0 < R) (k : Space) :
    coreDefect (smearAt R) k = 4*π := by
  rw [smearAt,smear_regular.defect_dilate hr]
  exact smear_regular.cubic_source smear_flat _

theorem cloudHeight_pos (hr : 0 < R) : 0 < cloudHeight R := by
  have := smearMass_pos
  unfold cloudHeight
  positivity

theorem smear_cont (hr : 0 < R) (ℓ : ℝ) : Continuous (smearKernel ℓ R) :=
  continuous_const.mul (((cut_flat hr).smooth.continuous.comp (siteRadius_cont ℓ)).pow _)

theorem smear_bounds (hr : 0 < R) (ℓ : ℝ) (z : Site) :
    0 ≤ smearKernel ℓ R z ∧ smearKernel ℓ R z ≤ cloudHeight R :=
  ⟨mul_nonneg (cloudHeight_pos hr).le (sq_nonneg _),
    mul_le_of_le_one_right (cloudHeight_pos hr).le
      (pow_le_one₀ unitCore.nonneg unitCore.le_one)⟩

theorem smearRad_far (hr : 0 < R) (hx : R ≤ r) : smearRad R r = 0 := by
  simp [smearRad,cut_zero hr hx]

theorem smearRad_near (hr : 0 < R) (hx : 0 ≤ r) (hy : r ≤ R/2) :
    smearRad R r = cloudHeight R := by simp [smearRad,cut_one hr hx hy]

theorem lossFar (hr : 0 < R) (hx : R ≤ r) : lossRad R r = 0 := by
  have he : 1 ≤ R⁻¹ * r := by rwa [inv_mul_eq_div,one_le_div hr]
  simp [lossRad,radQuot,smearAt,stretchProfile,smear_far he]

theorem loss_nn (hr : 0 < R) (hx : 0 ≤ r) : 0 ≤ lossRad R r :=
  div_nonneg (div_nonneg (smear_positive (mul_nonneg (inv_nonneg.mpr hr.le) hx)) hx)
    (by positivity)

theorem smear_density (hr : 0 < R) (hx : 0 < r) :
    radQuot (deriv (deriv (smearAt R))) r / (4*π) = smearRad R r := by
  have hm := smearMass_pos
  rw [smearAt,smear_regular.stretch_second,radQuot,smear_d2 (by positivity)]
  have he : cutProfile 1 (R⁻¹*r) = cutProfile R r := by
    simp [cutProfile,stretchProfile]
  rw [he,smearRad,cloudHeight]
  field_simp

theorem loss_finite (hr : 0 < R) (hx : 0 ≤ r) :
    lossRad R r ≤ profileSup smearProfile / (4*π) * ballPower R 1 r := by
  rcases hx.eq_or_lt with h|h
  · simp [← h,lossRad,radQuot,ballPower]
  by_cases hR : r ≤ R
  · rw [ballPower,Set.indicator_of_mem (show r ∈ Set.Ioc 0 R from ⟨h,hR⟩),pow_one,
      lossRad,radQuot]
    have hh : smearAt R r ≤ profileSup smearProfile :=
      (Real.le_norm_self _).trans (smear_regular.sup _)
    field_simp
    exact hh
  rw [lossFar hr (le_of_not_ge hR),ballPower,
    Set.indicator_of_notMem (show r ∉ Set.Ioc 0 R from fun ht ↦ hR ht.2),mul_zero]

end CoulombBEC
