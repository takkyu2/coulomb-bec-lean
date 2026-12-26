module

public import CoulombBEC.HeatIntegration

/-!
# Differentiation of a time-dependent weighted norm on the compact torus
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {s : ℝ} {U W : Torus N → ℝ} {f g : ℝ → Torus N → ℝ}

theorem torus_derivative (hc : Continuous (Function.uncurry f))
    (hh : Continuous (Function.uncurry g))
    (hd : ∀ t X, HasDerivAt (fun r ↦ f r X) (g t X) t) (s : ℝ) :
    HasDerivAt (fun t ↦ ∫ X, f t X) (∫ X, g s X) s := by
  obtain ⟨C,hC⟩ := ((isCompact_closedBall s 1).prod
    (isCompact_univ (X:=Torus N))).exists_bound_of_continuousOn hh.continuousOn
  have ha (t) : Continuous (f t) := hc.comp (continuous_const.prodMk continuous_id)
  have hb : Continuous (g s) := hh.comp (continuous_const.prodMk continuous_id)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=f) (F':=g)
    (Metric.closedBall_mem_nhds _ zero_lt_one)
    (Eventually.of_forall fun t ↦ (ha t).aestronglyMeasurable) (cont_int (ha s))
    hb.aestronglyMeasurable (ae_of_all _ fun X t ht ↦ hC (t,X) ⟨ht,Set.mem_univ _⟩)
    (integrable_const C) (ae_of_all _ fun X t _ ↦ hd t X)).2

def movingTest (U W : Torus N → ℝ) (s : ℝ) := U - s • W

def heatWeight (U W : Torus N → ℝ) (F : ℝ → FieldFn N) (s : ℝ) :=
  weightedWave (movingTest U W s) (F s)

def heatRate (U W : Torus N → ℝ) (F G : ℝ → FieldFn N) (s : ℝ) (X : Torus N) :=
  2 * ((conj (heatWeight U W F s X) * heatWeight U W G s X).re -
    W X * ‖heatWeight U W F s X‖^2)

variable {F G : ℝ → FieldFn N}

theorem heatWeight_cont (hu : Continuous U) (hw : Continuous W) (hf : Continuous (Function.uncurry F)) :
    Continuous (Function.uncurry (heatWeight U W F)) := by
  change Continuous (fun p : ℝ × Torus N ↦ (Real.exp (U p.2 - p.1 * W p.2):ℂ) *
    Function.uncurry F p)
  exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    ((hu.comp continuous_snd).sub (continuous_fst.mul (hw.comp continuous_snd))))).mul hf

theorem heatWeight_diff (U W : Torus N → ℝ) {X : Torus N}
    (h : HasDerivAt (fun r ↦ F r X) (G s X) s) :
    HasDerivAt (fun r ↦ ‖heatWeight U W F r X‖^2) (heatRate U W F G s X) s := by
  have he : HasDerivAt (fun r : ℝ ↦ (Real.exp (U X - r*W X):ℂ)) (↑(Real.exp (U X-s*W X) *
      (-W X))) s := by
    simpa using (((hasDerivAt_id' s).mul_const (W X)).const_sub (U X)).exp.ofReal_comp
  have hh : HasDerivAt (fun r ↦ heatWeight U W F r X)
      (heatWeight U W G s X - (W X:ℂ)*heatWeight U W F s X) s := by
    convert he.fun_mul h using 1
    · rfl
    simp only [heatWeight,movingTest,weightedWave,expWeight,complexifyField,Pi.mul_apply,
      Function.comp_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,
      Complex.ofReal_neg]
    ring
  convert hh.norm_sq using 1
  simp only [heatRate,Complex.inner,sub_mul,Complex.sub_re,
    ← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im]
  ring

theorem heatWeight_derivative (hu : Continuous U) (hw : Continuous W)
    (hf : Continuous (Function.uncurry F)) (hg : Continuous (Function.uncurry G))
    (hd : ∀ t X, HasDerivAt (fun r ↦ F r X) (G t X) t) (s : ℝ) :
    HasDerivAt (fun r ↦ normSq (heatWeight U W F r))
      (∫ X, heatRate U W F G s X) s := by
  have ha := heatWeight_cont hu hw hf
  have hb := heatWeight_cont hu hw hg
  refine torus_derivative (f:=fun r X ↦ ‖heatWeight U W F r X‖^2) (g:=heatRate U W F G)
    ?_ ?_ (fun t X ↦ heatWeight_diff U W (hd t X)) s
  · change Continuous (fun p : ℝ × Torus N ↦ ‖Function.uncurry (heatWeight U W F) p‖^2)
    exact ha.norm.pow 2
  change Continuous (fun p : ℝ × Torus N ↦ 2 * ((conj (Function.uncurry
    (heatWeight U W F) p) * Function.uncurry (heatWeight U W G) p).re -
      W p.2 * ‖Function.uncurry (heatWeight U W F) p‖^2))
  fun_prop

end CoulombBEC
