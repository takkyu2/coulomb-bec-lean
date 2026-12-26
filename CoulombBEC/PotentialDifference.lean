module

public import CoulombBEC.ShortExponent

/-!
# Strong differentiation without boundedness at two-particle collisions
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {F G : FieldFn N} {U : Torus N → ℝ} {B : ℝ} {A : ℝ → FieldFn N}

def timeFactor (U : Torus N → ℝ) (t : ℝ) := expWeight (fun X ↦ shortTime t * U X)
def gainQuot (U : Torus N → ℝ) (F : FieldFn N) (t : ℝ) : FieldFn N :=
  fun X ↦ (expSlope (shortTime t) (U X):ℂ) * F X

theorem timeFactor_bound (hu : AEStronglyMeasurable U volume) (hb : ∀ X, U X ≤ B) (t : ℝ) :
    Essential (timeFactor U t) (Real.exp |B|) := by
  refine ⟨Complex.continuous_ofReal.comp_aestronglyMeasurable
    (Real.continuous_exp.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.mul hu)),ae_of_all _ fun X ↦ ?_⟩
  simp only [timeFactor,expWeight,complexifyField,Function.comp_apply,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact short_rate_le (hb X) (shortTime_nn t) (shortTime_le t)

theorem scaled_int (hg : MemLp G 2 volume) (C : ℝ) :
    Integrable (fun X ↦ (C * ‖G X‖)^2) volume := by
  simp only [mul_pow]
  exact (normSq_int hg).const_mul _

theorem Strong.timeFactor_mul (h : Strong A G) (hu : AEStronglyMeasurable U volume)
    (hb : ∀ X, U X ≤ B) : Strong (fun t X ↦ timeFactor U t X * A t X) G := by
  have ht := timeFactor_bound hu hb
  refine h.product (Strong.fixed h.lim) ht (Strong.dominated
    (fun t ↦ ((ht t).lp h.lim).aestronglyMeasurable) h.lim (scaled_int h.lim (Real.exp |B|))
    (fun t ↦ (ht t).bound.mono fun X hx ↦ ?_) (ae_of_all _ fun X ↦ ?_))
  · exact (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  simpa only [timeFactor,expWeight,complexifyField,Function.comp_apply,zero_mul,
    Real.exp_zero,Complex.ofReal_one,one_mul] using
    (((Complex.continuous_ofReal.tendsto _).comp
      (shortTime_zero.mul_const (U X)).rexp).mul_const (G X))

theorem gainQuot_strong (hu : AEStronglyMeasurable U volume) (hb : ∀ X, U X ≤ B)
    (hf : MemLp F 2 volume) (hg : MemLp G 2 volume) (he : ∀ᵐ X, (U X:ℂ)*F X = G X) :
    Strong (gainQuot U F) G := by
  refine Strong.dominated (fun t ↦ ?_) hg (scaled_int hg (Real.exp |B|))
    (fun t ↦ ?_) (he.mono fun X hX ↦ ?_)
  · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.mul ((Real.continuous_exp.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.mul hu)).sub aestronglyMeasurable_const))).mul
        hf.aestronglyMeasurable
  · filter_upwards [he] with X hX
    rw [gainQuot,← hX,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (expSlope_bound (hb X)
      (shortTime_nn t) (shortTime_le t)) (norm_nonneg _)
  rw [← hX]
  refine (((Complex.continuous_ofReal.tendsto _).comp (expSlope_limit (U X))).mul_const
    (F X)).congr' ?_
  filter_upwards [shortTime_eq] with t ht
  simp [gainQuot,ht]

end CoulombBEC
