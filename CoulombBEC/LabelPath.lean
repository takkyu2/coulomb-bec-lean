module

public import CoulombBEC.PairDependence

/-!
# Moving one label in a physical direction on the periodic cube
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ σ R ε : ℝ} {i j k l : Fin N} {X : Torus N} {p : Wave}

open scoped ContDiff

def labelStep (ℓ : ℝ) (X : Torus N) (i : Fin N) (y : Space) (t : ℝ) :=
  X + place i (shiftBy ℓ (t • y))

def labelVector (i : Fin N) (y : Space) : Positions N :=
  ∑ c : Three, y c • axisBasis (i,c)

@[simp] theorem labelStep_zero (ℓ : ℝ) (X : Torus N) (i : Fin N) (y : Space) :
    labelStep ℓ X i y 0 = X := by
  funext a
  simp [labelStep,place,shiftBy]

theorem labelStep_chart (ℓ : ℝ) (x : Positions N) (i : Fin N) (y : Space) (t : ℝ) :
    wrap ℓ (x + t • labelVector i y) = labelStep ℓ (wrap ℓ x) i y t := by
  rw [wrap_plus,labelStep]
  congr 1
  funext a
  rcases a with ⟨j,c⟩
  by_cases h : j = i
  · simp [wrap,labelVector,Finset.sum_apply,axisBasis,h,place,shiftBy,Pi.single_apply]
  simp [wrap,labelVector,Finset.sum_apply,axisBasis,h,place]

theorem BoxSmooth.label_deriv {U : FieldFn N} (h : BoxSmooth ℓ U) (hl : 0 < ℓ)
    (X : Torus N) (i : Fin N) (y : Space) (t : ℝ) :
    HasDerivAt (fun s ↦ U (labelStep ℓ X i y s))
      (∑ c : Three, y c • axisD ℓ (i,c) U (labelStep ℓ X i y t)) t := by
  obtain ⟨x,rfl⟩ := wrap_onto hl X
  have hm : HasDerivAt (fun s : ℝ ↦ x + s • labelVector i y) (labelVector i y) t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (labelVector i y)).const_add x
  have hd := (show ContDiff ℝ ∞ (U ∘ wrap ℓ) from h).differentiable (by simp)
  have ht := (hd (x + t • labelVector i y)).hasFDerivAt.comp_hasDerivAt t hm
  simp only [Function.comp_def,labelStep_chart] at ht
  convert ht using 1
  have hv (c) : axisD ℓ (i,c) U (labelStep ℓ (wrap ℓ x) i y t) =
      fderiv ℝ (U ∘ wrap ℓ) (x + t • labelVector i y) (axisBasis (i,c)) := by
    rw [← labelStep_chart]
    exact (h.line _ _).deriv
  simp only [hv]
  exact (show ∀ L : Positions N →L[ℝ] ℂ,
    ∑ c : Three, y c • L (axisBasis (i,c)) = L (labelVector i y) by
      intro L; simp [labelVector]) _

theorem BoxSmooth.step_bound {U : FieldFn N} (h : BoxSmooth ℓ U) (hl : 0 < ℓ)
    (X : Torus N) (i : Fin N) (y : Space) {B : ℝ} (hb : ∀ t ∈ Set.Ico (0:ℝ) 1,
      ∀ c, ‖pD ℓ (i,c) U (labelStep ℓ X i y t)‖ ≤ B) :
    ‖U (labelStep ℓ X i y 1) - U X‖ ≤ 3*(‖y‖*B) := by
  have hv (t) (ht : t ∈ Set.Ico (0:ℝ) 1) :
      ‖∑ c : Three, y c • axisD ℓ (i,c) U (labelStep ℓ X i y t)‖ ≤ 3*(‖y‖*B) := by
    refine (norm_sum_le _ _).trans (le_trans (b := ∑ _ : Three, ‖y‖*B) ?_ ?_)
    · refine sum_le_sum fun c _ ↦ ?_
      rw [norm_smul]
      refine mul_le_mul (PiLp.norm_apply_le y c) ?_ (norm_nonneg _) (norm_nonneg _)
      simpa [pD,norm_smul] using hb t ht c
    simp [nsmul_eq_mul]
  simpa only [labelStep_zero,sub_zero,mul_one] using
    norm_image_sub_le_of_norm_deriv_le_segment' (fun t _ ↦
      (h.label_deriv hl X i y t).hasDerivWithinAt) hv 1 (Set.right_mem_Icc.mpr zero_le_one)

end CoulombBEC
