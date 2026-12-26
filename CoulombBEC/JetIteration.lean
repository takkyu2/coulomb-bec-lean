module

public import CoulombBEC.JetDifference

/-!
# An exact soft selector from iterating a strictly contractive real multiplier
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ C : ℝ} {F U V : FieldFn N} {dU dV : Axis N → FieldFn N}
    {H : Torus N → ℝ}

def jetIncrement (C : ℝ) (H : Torus N → ℝ) (V : FieldFn N) (dV : Axis N → FieldFn N)
    (U : FieldFn N) (dU : Axis N → FieldFn N) (X : Torus N) :=
  jetDebt C H U dU X -
    jetDebt C H (fun X ↦ V X * U X) (productJet V dV U dU) X -
    4 * C * (jetEnergy dV X * ‖U X‖^2)

theorem Observable.increment_cont (hu : Observable ℓ U dU) (hv : Observable ℓ V dV)
    (hh : Continuous H) (C : ℝ) : Continuous (jetIncrement C H V dV U dU) :=
  ((hu.debt_cont hh C).sub ((hv.mul hu).debt_cont hh C)).sub
    (continuous_const.mul (hv.energy_cont.mul (hu.cont.1.norm.pow _)))

theorem jetIncrement_step (hf : MemLp F 2 volume) (hh : Continuous H) (hc : 0 ≤ C)
    (h : JetBound ℓ C F H) (hv : Observable ℓ V dV) (hr : ∀ X, conj (V X) = V X)
    (hs : ∀ X, ‖V X‖ ≤ 1/2) (hu : Observable ℓ U dU) :
    expect F (jetIncrement C H V dV U dU) ≤
      expect F (jetIncrement C H V dV (fun X ↦ V X * U X) (productJet V dV U dU)) := by
  let W := fun X ↦ V X * U X
  let dW := productJet V dV U dU
  let R := fun X ↦ V X * W X
  let dR := productJet V dV W dW
  have hw : Observable ℓ W dW := hv.mul hu
  have ha : Observable ℓ (fun X ↦ U X - R X) (fun a X ↦ dU a X - dR a X) :=
    hu.sub (hv.mul hw)
  rw [← sub_nonpos,← expect_sub hf (hu.increment_cont hv hh C) (hw.increment_cont hv hh C)]
  refine le_trans (expect_mono hf
    ((hu.increment_cont hv hh C).sub (hw.increment_cont hv hh C)) (ha.debt_cont hh C) ?_)
    (h.debt hf hh ha)
  intro X
  have he := jetDebt_second C H hr dV U dU X
  have hv' : ‖W X‖^2 ≤ 1/4 * ‖U X‖^2 := by
    rw [show W X = V X * U X from rfl,norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith [hs X,norm_nonneg (V X)]) (sq_nonneg _)
  have he' := mul_le_mul_of_nonneg_left hv' (mul_nonneg hc
    (show 0 ≤ jetEnergy dV X from sum_nonneg fun _ _ ↦ sq_nonneg _))
  unfold jetIncrement
  dsimp only at he
  dsimp only [W,dW,R,dR] at *
  linear_combination he + 4 * he' + (mul_nonneg hc (mul_nonneg
    (show 0 ≤ jetEnergy dV X from sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg ‖U X‖)))

theorem jetIncrement_iter (hf : MemLp F 2 volume) (hh : Continuous H) (hc : 0 ≤ C)
    (h : JetBound ℓ C F H) (hv : Observable ℓ V dV) (hr : ∀ X, conj (V X) = V X)
    (hs : ∀ X, ‖V X‖ ≤ 1/2) (n : ℕ) (hu : Observable ℓ U dU) :
    expect F (jetIncrement C H V dV U dU) ≤
      (1/2:ℝ)^n * expect F (fun X ↦ |H X| * ‖U X‖^2) := by
  have hA : Continuous (fun X ↦ |H X| * ‖U X‖^2) := hh.abs.mul (hu.cont.1.norm.pow _)
  induction n generalizing U dU with
  | zero =>
    rw [pow_zero,one_mul]
    refine expect_mono hf (hu.increment_cont hv hh C) hA fun X ↦ ?_
    unfold jetIncrement jetDebt
    simp only [norm_mul,mul_pow]
    have h1 := mul_le_mul_of_nonneg_left (jet_product_le hs dV U dU X) hc
    have h2 : H X * (1 - ‖V X‖^2) ≤ |H X| := by
      exact (mul_le_mul_of_nonneg_right (le_abs_self _) (by nlinarith [hs X,norm_nonneg (V X)] : 0 ≤ 1 - ‖V X‖^2)).trans (mul_le_of_le_one_right (abs_nonneg _)
          (sub_le_self _ (sq_nonneg _)))
    have h3 : 0 ≤ jetEnergy dV X := sum_nonneg fun _ _ ↦ sq_nonneg _
    linear_combination h1 + mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖U X‖) +
      2 * mul_nonneg hc (mul_nonneg h3 (sq_nonneg ‖U X‖))
  | succ n ih =>
    refine (jetIncrement_step hf hh hc h hv hr hs hu).trans ((ih (hv.mul hu)
      (hh.abs.mul ((hv.mul hu).cont.1.norm.pow _))).trans ?_)
    rw [pow_succ,mul_assoc,← expect_scale F (1/2)]
    refine mul_le_mul_of_nonneg_left (expect_mono hf
      (show Continuous (fun X ↦ |H X| * ‖V X * U X‖^2) from
        hh.abs.mul ((hv.mul hu).cont.1.norm.pow _)) (show Continuous (fun X ↦ 1/2 * (|H X| * ‖U X‖^2)) from continuous_const.mul hA) ?_) (by positivity)
    intro X
    rw [norm_mul,mul_pow,mul_left_comm (1/2:ℝ)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by
      nlinarith [hs X,norm_nonneg (V X)]) (sq_nonneg _)) (abs_nonneg _)

theorem JetBound.select_real {Q : Torus N → ℝ}
    (hf : MemLp F 2 volume) (hh : Continuous H) (hq : Continuous Q) (hc : 0 ≤ C)
    (h : JetBound ℓ C F H) (h' : JetBound ℓ C F (fun X ↦ H X + Q X))
    (hv : Observable ℓ V dV) (hr : ∀ X, conj (V X) = V X)
    (hs : ∀ X, ‖V X‖ ≤ 1/2) :
    JetBound ℓ C F (fun X ↦ H X + (Q X * ‖V X‖^2 - 4*C * jetEnergy dV X)) := by
  intro U dU hu
  have ht : Tendsto (fun n : ℕ ↦ (1/2:ℝ)^n * expect F (fun X ↦ |H X| * ‖U X‖^2))
      atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).mul_const (expect F (fun X ↦ |H X| * ‖U X‖^2)))
  have he := add_nonpos
    (ge_of_tendsto' ht fun n ↦ jetIncrement_iter hf hh hc h hv hr hs n hu)
    (h'.debt hf (hh.add hq) (hv.mul hu))
  rw [← expect_add hf (hu.increment_cont hv hh C) ((hv.mul hu).debt_cont (H := fun X ↦ H X + Q X) (hh.add hq) C)] at he
  have hl : Continuous (fun X ↦ (H X + (Q X * ‖V X‖^2 - 4*C * jetEnergy dV X)) * ‖U X‖^2) :=
    (hh.add ((hq.mul (hv.cont.1.norm.pow _)).sub (continuous_const.mul hv.energy_cont))).mul
      (hu.cont.1.norm.pow _)
  have hr' : Continuous (fun X ↦ C * jetEnergy dU X) := continuous_const.mul hu.energy_cont
  rw [← sub_nonpos,← expect_scale,← expect_sub hf hl hr']
  refine le_trans (le_of_eq (congrArg (expect F) (funext fun X ↦ ?_))) he
  simp only [jetIncrement,jetDebt,norm_mul,mul_pow,jetEnergy,productJet]
  ring

end CoulombBEC
