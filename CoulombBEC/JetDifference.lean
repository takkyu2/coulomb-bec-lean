module

public import CoulombBEC.JetPartition

/-!
# A second discrete difference of a quadratic form along repeated multiplication
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ C : ℝ} {F U V : FieldFn N} {dU dV : Axis N → FieldFn N}
    {H : Torus N → ℝ}

def jetDebt (C : ℝ) (H : Torus N → ℝ) (U : FieldFn N) (dU : Axis N → FieldFn N)
    (X : Torus N) := H X * ‖U X‖^2 - C * jetEnergy dU X

theorem Observable.debt_cont (h : Observable ℓ U dU) (hh : Continuous H) (C : ℝ) :
    Continuous (jetDebt C H U dU) :=
  (hh.mul (h.cont.1.norm.pow _)).sub (continuous_const.mul h.energy_cont)

theorem JetBound.debt (h : JetBound ℓ C F H) (hf : MemLp F 2 volume) (hh : Continuous H)
    (hu : Observable ℓ U dU) : expect F (jetDebt C H U dU) ≤ 0 := by
  unfold jetDebt
  have hl : Continuous (fun X ↦ H X * ‖U X‖^2) := hh.mul (hu.cont.1.norm.pow _)
  have hr : Continuous (fun X ↦ C * jetEnergy dU X) := continuous_const.mul hu.energy_cont
  rw [expect_sub hf hl hr,
    expect_scale]
  exact sub_nonpos.mpr (h hu)

theorem real_second {v : ℂ} (hv : conj v = v) (a u w : ℂ) :
    ‖a‖^2 - 2 * ‖w*u+v*a‖^2 + ‖w*(v*u)+v*(w*u+v*a)‖^2 =
      ‖a-(w*(v*u)+v*(w*u+v*a))‖^2 - 2 * ‖w‖^2 * ‖u‖^2 := by
  have hi : v.im = 0 := by
    have h := congrArg Complex.im hv
    rw [Complex.conj_im] at h
    linarith
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,
    Complex.sub_im,Complex.mul_re,Complex.mul_im,hi,zero_mul,add_zero,sub_zero]
  ring

theorem jetDebt_second (C : ℝ) (H : Torus N → ℝ) (hv : ∀ X, conj (V X) = V X)
    (dV : Axis N → FieldFn N) (U : FieldFn N) (dU : Axis N → FieldFn N)
    (X : Torus N) :
    let W := fun X ↦ V X * U X
    let dW := productJet V dV U dU
    let R := fun X ↦ V X * W X
    let dR := productJet V dV W dW
    jetDebt C H U dU X - 2 * jetDebt C H W dW X + jetDebt C H R dR X =
      jetDebt C H (fun X ↦ U X - R X) (fun a X ↦ dU a X - dR a X) X +
      2 * C * (jetEnergy dV X * ‖U X‖^2) := by
  intro W dW R dR
  have hm : ‖U X‖^2 - 2 * ‖W X‖^2 + ‖R X‖^2 = ‖U X - R X‖^2 := by
    simpa only [zero_mul,mul_zero,zero_add,add_zero,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,sub_zero] using real_second (hv X) (U X) 0 0
  have he : jetEnergy dU X - 2 * jetEnergy dW X + jetEnergy dR X =
      jetEnergy (fun a X ↦ dU a X - dR a X) X - 2 * (jetEnergy dV X * ‖U X‖^2) := by
    simp only [jetEnergy,sum_mul,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [← mul_assoc (2:ℝ)]
    exact real_second (hv X) (dU a X) (U X) (dV a X)
  unfold jetDebt
  linear_combination H X * hm - C * he

theorem jet_product_le (hv : ∀ X, ‖V X‖ ≤ 1/2)
    (dV : Axis N → FieldFn N) (U : FieldFn N) (dU : Axis N → FieldFn N) (X : Torus N) :
    jetEnergy (productJet V dV U dU) X ≤ jetEnergy dU X + 2 * (jetEnergy dV X * ‖U X‖^2) := by
  simp only [jetEnergy,productJet,sum_mul,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun a _ ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_add_le _ _) |>.trans ?_
  rw [norm_mul,norm_mul]
  have h := mul_le_mul_of_nonneg_right (show ‖V X‖ ^ 2 ≤ 1/4 by
    nlinarith [hv X,norm_nonneg (V X)]) (sq_nonneg ‖dU a X‖)
  nlinarith [sq_nonneg (‖dV a X‖ * ‖U X‖ - ‖V X‖ * ‖dU a X‖),sq_nonneg ‖dU a X‖]

end CoulombBEC
