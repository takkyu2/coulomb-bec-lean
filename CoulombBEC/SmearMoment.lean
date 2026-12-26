module

public import CoulombBEC.CubicCore

/-!
# Radial moments of a compactly supported nonnegative charge cloud
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real Set
open scoped ContDiff
variable {f g : ℝ → ℝ} {R c : ℝ}

def cloudPower (n : ℕ) (r : ℝ) := r^n * cutProfile 1 r ^ 2
def outerMoment (n : ℕ) (r : ℝ) := ∫ s in r..1, cloudPower n s
def smearMass := outerMoment 2 0

theorem cloudPower_smooth (n : ℕ) : ContDiff ℝ ∞ (cloudPower n) :=
  (contDiff_id.pow n).mul ((cut_flat zero_lt_one).smooth.pow 2)

theorem moment_d (n : ℕ) (r : ℝ) : HasDerivAt (outerMoment n) (-cloudPower n r) r := by
  have hc := (cloudPower_smooth n).continuous
  exact intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable r 1)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem moment_smooth (n : ℕ) : ContDiff ℝ ∞ (outerMoment n) := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun r ↦ (moment_d n r).differentiableAt,?_⟩
  rw [show deriv (outerMoment n) = fun r ↦ -cloudPower n r from
    funext fun r ↦ (moment_d n r).deriv]
  exact (cloudPower_smooth n).neg

theorem smearMass_pos : 0 < smearMass := by
  refine intervalIntegral.integral_pos zero_lt_one (cloudPower_smooth 2).continuous.continuousOn
    (fun x _ ↦ mul_nonneg (sq_nonneg x) (sq_nonneg _)) ⟨1/2,by norm_num,?_⟩
  rw [cloudPower,cut_one zero_lt_one (by norm_num) le_rfl]
  norm_num

theorem moment_far (n : ℕ) {r : ℝ} (hr : 1 ≤ r) : outerMoment n r = 0 := by
  unfold outerMoment
  rw [intervalIntegral.integral_symm]
  have he : EqOn (cloudPower n) (fun _ ↦ 0) (uIcc 1 r) := by
    rw [uIcc_of_le hr]
    exact fun x hx ↦ by simp only [cloudPower,cut_zero zero_lt_one hx.1,ne_eq,
      OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
  rw [intervalIntegral.integral_congr he]
  simp

theorem moment_near (n : ℕ) {r : ℝ} (hr : |r| ≤ 1/2) :
    outerMoment n r = outerMoment n 0 - r^(n+1) / (↑n+1) := by
  have he : EqOn (cloudPower n) (fun x ↦ x^n) (uIcc 0 r) := by
    intro x hx
    have hx' : |x| ≤ 1/2 := by
      rcases mem_uIcc.mp hx with hx|hx <;> rw [abs_le] at hr ⊢ <;> constructor <;> linarith
    have ht : cutProfile 1 x = 1 := by
      apply unitCore.one_of_mem_closedBall
      rw [Metric.mem_closedBall,dist_zero_right,inv_one,one_mul,Real.norm_eq_abs]
      exact hx'
    simp [cloudPower,ht]
  have hc := (cloudPower_smooth n).continuous
  have ht := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 r) (hc.intervalIntegrable r 1) (μ:=volume)
  rw [intervalIntegral.integral_congr he,integral_pow,zero_pow (Nat.succ_ne_zero _),
    sub_zero] at ht
  exact eq_sub_of_add_eq' ht

end CoulombBEC
