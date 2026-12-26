module

public import CoulombBEC.SmoothLower
public import CoulombBEC.HeatClosure

/-!
# A genuine point-charge multiplication step on L²
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {b : Box} {s : ℝ} {F : FieldFn b.N} {U V : Torus N → ℝ} {G : FieldFn N}

def pointLayer (b : Box) (E s : ℝ) (F : FieldFn b.N) :=
  weightedWave (fun X ↦ s*(E-pointEnergy b X)) F

theorem weight_norm (V : Torus N → ℝ) (G : FieldFn N) (X : Torus N) :
    ‖weightedWave V G X‖ = Real.exp (V X) * ‖G X‖ := by
  simp only [weightedWave,expWeight,complexifyField,Pi.mul_apply,Function.comp_apply,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]

theorem weight_lp (hu : Continuous U) (hg : MemLp G 2 volume) :
    MemLp (weightedWave U G) 2 volume := by
  have hc : Continuous (expWeight U) := Complex.continuous_ofReal.comp (Real.continuous_exp.comp hu)
  exact BoundedWave.lp ⟨hc.aestronglyMeasurable,
    (HasCompactSupport.of_compactSpace _).exists_bound_of_continuous hc⟩ hg

theorem point_exp (hl : 1 < b.side/2) (hs : 0 ≤ s) (E : ℝ) :
    BoundedWave (expWeight (fun X ↦ s*(E-pointEnergy b X))) := by
  obtain ⟨C,hC⟩ := green_floor b
  refine ⟨?_,Real.exp (s*(E-C)),fun X ↦ ?_⟩
  · exact Complex.continuous_ofReal.comp_aestronglyMeasurable
      (Real.continuous_exp.comp_aestronglyMeasurable
        ((aestronglyMeasurable_const).mul
        (aestronglyMeasurable_const.sub (point_int hl).aestronglyMeasurable)))
  simp only [expWeight,complexifyField,Function.comp_apply,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_left (hC X) E) hs)

theorem point_layer_lp (hl : 1 < b.side/2) (hs : 0 ≤ s) (E : ℝ) (hf : MemLp F 2 volume) :
    MemLp (pointLayer b E s F) 2 volume :=
  (point_exp hl hs E).lp hf

theorem weighted_layer_le (hl : 1 < b.side/2) (hs : 0 ≤ s) (E : ℝ) {W U : Torus b.N → ℝ}
    (hu : Continuous U) (hw : Continuous W) (hle : W ≤ᵐ[volume] pointEnergy b)
    (hf : MemLp F 2 volume) (A : ℝ) :
    normSq (weightedWave U (pointLayer b E s F)) ≤
      Real.exp (s*(E-A))^2 * normSq (weightedWave (movingTest U (fun X ↦ -A + W X) s) F) := by
  have hc : Continuous (movingTest U (fun X ↦ -A + W X) s) :=
    hu.sub (continuous_const.smul (continuous_const.add hw))
  rw [normSq,normSq,← integral_const_mul]
  refine integral_mono_ae (normSq_int (weight_lp hu (point_layer_lp hl hs E hf)))
    ((normSq_int (weight_lp hc hf)).const_mul _) ?_
  filter_upwards [hle] with X hx
  rw [weight_norm,pointLayer,weight_norm,weight_norm,← mul_pow,← mul_assoc,← mul_assoc,
    ← Real.exp_add,← Real.exp_add]
  refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (norm_nonneg _)) 2
  simp only [movingTest,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left hx hs]

end CoulombBEC
