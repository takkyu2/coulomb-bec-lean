module

public import CoulombBEC.SmearMoment

/-!
# The positive potential removed by smearing a point charge
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real Set
open scoped ContDiff
variable {f g : ℝ → ℝ} {R c : ℝ}

def outerDeficit (r : ℝ) := outerMoment 2 r - r * outerMoment 1 r
def smearProfile (r : ℝ) := cutProfile 4 r * (outerDeficit r / smearMass)

theorem smear_regular : CoreRegular smearProfile :=
  ⟨(cut_flat (by norm_num : (0:ℝ)<4)).smooth.mul
    (((moment_smooth 2).sub (contDiff_id.mul (moment_smooth 1))).div_const smearMass),
    (cut_flat (by norm_num : (0:ℝ)<4)).compact.mul_right⟩

theorem smear_flat :
    smearProfile =ᶠ[𝓝 0] fun r ↦ 1 + (-outerMoment 1 0 / smearMass)*r +
      (1/(6*smearMass))*r^3 := by
  have hm := smearMass_pos
  filter_upwards [(cut_flat (by norm_num : (0:ℝ)<4)).flat,
    Metric.closedBall_mem_nhds (0:ℝ) (by norm_num : (0:ℝ)<1/2)] with r ht hr
  rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] at hr
  rw [smearProfile,ht,outerDeficit,moment_near 2 hr,moment_near 1 hr]
  change 1 * ((smearMass - _ - _)/smearMass) = _
  norm_num
  field_simp
  ring

theorem smear_positive {r : ℝ} (hr : 0 ≤ r) : 0 ≤ smearProfile r := by
  unfold smearProfile
  refine mul_nonneg unitCore.nonneg (div_nonneg ?_ smearMass_pos.le)
  unfold outerDeficit
  rcases le_total 1 r with h|h
  · simp [moment_far 2 h,moment_far 1 h]
  unfold outerMoment
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub
    ((cloudPower_smooth 2).continuous.intervalIntegrable _ _)
    ((show Continuous (fun x ↦ r * cloudPower 1 x) from
      continuous_const.mul (cloudPower_smooth 1).continuous).intervalIntegrable _ _)]
  apply intervalIntegral.integral_nonneg h
  intro x hx
  have ht := mul_nonneg (mul_nonneg (hr.trans hx.1) (sub_nonneg.mpr hx.1))
    (sq_nonneg (cutProfile 1 x))
  unfold cloudPower
  linarith only [ht]

theorem smear_far {r : ℝ} (hr : 1 ≤ r) : smearProfile r = 0 := by
  simp [smearProfile,outerDeficit,moment_far 2 hr,moment_far 1 hr]

theorem smear_value {r : ℝ} (hr : -1 < r) : smearProfile r = outerDeficit r / smearMass := by
  rcases le_total 1 r with h|h
  · simp [smear_far h,outerDeficit,moment_far 2 h,moment_far 1 h]
  have ht : cutProfile 4 r = 1 := by
    apply unitCore.one_of_mem_closedBall
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]
    change |(4:ℝ)⁻¹ * r| ≤ 1/2
    rw [abs_le]
    constructor <;> linarith
  rw [smearProfile,ht,one_mul]

theorem outer_deficit_d (r : ℝ) :
    HasDerivAt outerDeficit (-outerMoment 1 r) r := by
  convert (moment_d 2 r).sub ((hasDerivAt_id' r).mul (moment_d 1 r)) using 1
  · rfl
  · unfold cloudPower
    ring

theorem smear_d2 {r : ℝ} (hr : 0 ≤ r) :
    deriv (deriv smearProfile) r = r * cutProfile 1 r ^2 / smearMass := by
  have he : smearProfile =ᶠ[𝓝 r] fun x ↦ outerDeficit x / smearMass := by
    filter_upwards [lt_mem_nhds (show -1 < r by linarith)] with x hx
    exact smear_value hx
  have hg : deriv (fun x ↦ outerDeficit x / smearMass) =
      fun x ↦ -outerMoment 1 x / smearMass :=
    funext fun x ↦ ((outer_deficit_d x).div_const _).deriv
  rw [he.deriv.deriv.eq_of_nhds,hg]
  have hd := ((moment_d 1 r).neg.div_const smearMass).deriv
  simp only [neg_neg,cloudPower,pow_one] at hd
  exact hd

end CoulombBEC
