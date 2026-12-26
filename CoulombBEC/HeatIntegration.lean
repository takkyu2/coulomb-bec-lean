module

public import CoulombBEC.TrialLower
public import CoulombBEC.ExponentialTest

/-!
# Integration by parts for a weighted heat solution on the labelled torus
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {F G : FieldFn N} {U : Torus N → ℝ}

def expWeight (U : Torus N → ℝ) := complexifyField (Real.exp ∘ U)

def weightedWave (U : Torus N → ℝ) (F : FieldFn N) := expWeight U * F

def boxLaplace (ℓ : ℝ) (F : FieldFn N) : FieldFn N :=
  ∑ a, axisD ℓ a (axisD ℓ a F)

theorem BoxSmooth.expWeight (hu : BoxSmooth ℓ U) :
    BoxSmooth ℓ (expWeight U) := (hu.compose Real.contDiff_exp).cplx

theorem BoxSmooth.weight (hu : BoxSmooth ℓ U) (hf : BoxSmooth ℓ F) :
    BoxSmooth ℓ (weightedWave U F) := hu.expWeight.mul hf

theorem BoxSmooth.d_weight (hu : BoxSmooth ℓ U) (hf : BoxSmooth ℓ F)
    (hl : 0 < ℓ) (a : Axis N) (X : Torus N) :
    axisD ℓ a (weightedWave U F) X =
      Real.exp (U X) * (((axisD ℓ a U X : ℝ):ℂ)*F X + axisD ℓ a F X) := by
  have he : axisD ℓ a (Real.exp ∘ U) X = Real.exp (U X) * axisD ℓ a U X := by
    simpa [axisD,disp_zero] using (hu.slope hl a X).exp.deriv
  rw [weightedWave,hu.expWeight.d_mul hf hl,CoulombBEC.expWeight,(hu.compose Real.contDiff_exp).d_cplx hl]
  simp only [Pi.add_apply,Pi.mul_apply,complexifyField,he,Complex.ofReal_mul,Function.comp_apply]
  ring

theorem BoxSmooth.coordinate_ibp (hf : BoxSmooth ℓ F) (hg : BoxSmooth ℓ G)
    (hl : 0 < ℓ) (a : Axis N) :
    wavePair F (axisD ℓ a G) = -wavePair (axisD ℓ a F) G := by
  have he := (hf.axis_diff hl a).ibp (hg.axis_diff hl a)
  have hi : wavePair (pD ℓ a F) G = Complex.I * wavePair (axisD ℓ a F) G := by
    rw [wavePair_symm,pD]
    simp only [Pi.smul_def,smul_eq_mul,wavePair_smul,map_mul,map_neg,
      Complex.conj_I,neg_neg,← wavePair_symm]
  rw [hi,show wavePair F (pD ℓ a G) = -Complex.I * wavePair F (axisD ℓ a G)
    from wavePair_smul ..] at he
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [mul_neg,he,neg_mul,neg_neg]

theorem weight_square (r s : ℝ) (f g : ℂ) :
    (conj ((r:ℂ) * (s * ((r:ℂ)*f) + r*(s*f+g))) * g).re =
      ‖(r:ℂ) * (s*f+g)‖^2 - s^2*‖(r:ℂ)*f‖^2 := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

end CoulombBEC
