module

public import CoulombBEC.SmoothJets
public import CoulombBEC.PairAngle

/-!
# All physical chart derivatives of a single Fourier character
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open scoped ContDiff
variable {N : ℕ} {ℓ : ℝ}

def phaseRow (ℓ : ℝ) (k : Config N) : Positions N →L[ℝ] ℝ :=
  ∑ a : Axis N, component ℓ k a • (ContinuousLinearMap.proj a : Positions N →L[ℝ] ℝ)

def phaseOp (ℓ : ℝ) (k : Config N) : ℂ →L[ℝ] (Positions N →L[ℝ] ℂ) :=
  (ContinuousLinearMap.smulRightL ℝ (Positions N) ℂ (phaseRow ℓ k)).comp
    (Complex.I • ContinuousLinearMap.id ℝ ℂ)

theorem phaseRow_apply (ℓ : ℝ) (k : Config N) (x : Positions N) :
    phaseRow ℓ k x = ∑ a, component ℓ k a * x a := by
  simp [phaseRow]

theorem phaseRow_basis (ℓ : ℝ) (k : Config N) (a : Axis N) :
    phaseRow ℓ k (axisBasis a) = component ℓ k a := by
  simp [phaseRow_apply,axisBasis,Pi.single_apply]

theorem phaseOp_le (ℓ : ℝ) (i : Fin N) (p : Wave) :
    ‖phaseOp ℓ (kick i p)‖ ≤ 3 * radius ℓ p := by
  have hr := radius_nonneg ℓ p
  have hh : ‖phaseRow ℓ (kick i p)‖ ≤ 3 * radius ℓ p := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    rw [phaseRow_apply,Real.norm_eq_abs]
    refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
      (kick_one_sum ℓ i p) (norm_nonneg x)))
    rw [sum_mul]
    refine sum_le_sum fun a _ ↦ ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x a) (abs_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun c ↦ ?_
  change ‖(phaseRow ℓ (kick i p)).smulRight (Complex.I*c)‖ ≤ _
  rw [ContinuousLinearMap.norm_smulRight_apply,norm_mul,Complex.norm_I,one_mul]
  exact mul_le_mul_of_nonneg_right hh (norm_nonneg _)

theorem phase_fderiv (hl : 0 < ℓ) (k : Config N) (c : ℂ) :
    fderiv ℝ ((c • (character k : FieldFn N)) ∘ wrap ℓ) =
      phaseOp ℓ k ∘ ((c • (character k : FieldFn N)) ∘ wrap ℓ) := by
  funext x
  have hh (a : Axis N) :
      fderiv ℝ ((c • (character k : FieldFn N)) ∘ wrap ℓ) x (axisBasis a) =
      phaseOp ℓ k (c * character k (wrap ℓ x)) (axisBasis a) := by
    have he := (((BoxSmooth.phase ℓ k).scale c).line x a).deriv
    change axisD ℓ a (c • (character k : FieldFn N)) (wrap ℓ x) = _ at he
    rw [← he,(BoxSmooth.phase ℓ k).d_scale hl,phase_d]
    change c * (Complex.I * _ * _) = (phaseRow ℓ k (axisBasis a)) •
      (Complex.I * (c * character k (wrap ℓ x)))
    rw [phaseRow_basis,Complex.real_smul]
    ring
  apply ContinuousLinearMap.ext
  intro y
  have hy : y = ∑ a, y a • axisBasis a := by
    funext a
    simp [Finset.sum_apply,axisBasis,Pi.single_apply]
  rw [hy,map_sum,map_sum]
  exact sum_congr rfl fun a _ ↦ by rw [map_smul,map_smul,hh]; rfl

theorem phase_bound (hl : 0 < ℓ) (i : Fin N) (p : Wave) (c : ℂ)
    (n : ℕ) (x : Positions N) :
    ‖iteratedFDeriv ℝ n ((c • (character (kick i p) : FieldFn N)) ∘ wrap ℓ) x‖ ≤
      (3 * radius ℓ p)^n * ‖c‖ := by
  induction n with
  | zero => simp [norm_iteratedFDeriv_zero,character_norm]
  | succ n ih =>
    have hh : ContDiff ℝ ∞ ((c • (character (kick i p) : FieldFn N)) ∘ wrap ℓ) :=
      (BoxSmooth.phase ℓ _).scale c
    rw [← norm_iteratedFDeriv_fderiv,phase_fderiv hl,pow_succ',mul_assoc]
    exact ((phaseOp ℓ (kick i p)).norm_iteratedFDeriv_comp_left hh.contDiffAt
      (by simp)).trans (mul_le_mul (phaseOp_le ..) ih (norm_nonneg _)
        (mul_nonneg (by norm_num) (radius_nonneg ..)))

end CoulombBEC
