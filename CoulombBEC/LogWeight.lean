module

public import CoulombBEC.HardyEstimate
public import CoulombBEC.LogHessian

/-!
# Transfer of a squared position moment to a gradient-weighted expectation
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {A D : FieldFn N} {C : Torus N → ℝ} {r : ℝ}

theorem position_int (ha : MemLp A 2 volume) :
    Integrable C (positionLaw A) ↔ Integrable (fun X ↦ C X * ‖A X‖^2) volume := by
  rw [positionLaw,integrable_withDensity_iff_integrable_smul₀'
    ((normSq_int ha).aemeasurable.ennreal_ofReal)
    (ae_of_all _ (fun _ ↦ ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,mul_comm]

theorem crossed_meas {i : Fin N} {g : Site → ℝ} (hg : Measurable g) :
    Measurable (crossed g i) := by
  unfold crossed offSquare
  exact Finset.measurable_fun_sum _ fun x _ ↦
    (hg.comp ((continuous_site i).sub (continuous_site x.1)).measurable).mul
      (hg.comp ((continuous_site i).sub (continuous_site x.2)).measurable)

theorem crossed_nn {i : Fin N} {g : Site → ℝ} (hg : ∀ y, 0 ≤ g y) (X : Torus N) :
    0 ≤ crossed g i X := by
  unfold crossed offSquare
  exact sum_nonneg fun _ _ ↦ mul_nonneg (hg _) (hg _)

theorem log_young (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) (w : ℂ) (c : ℝ) :
    2 * (c * ‖w‖^2) ≤ (c^2 * ‖z‖^2)/r^2 + r^2 * ‖w/z*w‖^2 := by
  have hp := norm_pos_iff.mpr hz
  rw [norm_mul,norm_div]
  have hh : (c*‖z‖/r)*(r*(‖w‖/‖z‖*‖w‖)) = c*‖w‖^2 := by field_simp
  rw [← hh,← mul_pow,← mul_pow,← div_pow]
  nlinarith [sq_nonneg (c*‖z‖/r-r*(‖w‖/‖z‖*‖w‖))]

theorem gradient_weight_from_law (ha : MemLp A 2 volume) (hz : ∀ᵐ X, A X ≠ 0)
    (hd : MemLp D 2 volume) (hq : MemLp (fun X ↦ D X / A X * D X) 2 volume)
    (hm : Measurable C) (hn : ∀ X, 0 ≤ C X)
    (hc : Integrable (fun X ↦ C X ^ 2) (positionLaw A)) (hr : 0 < r) :
    Integrable (fun X ↦ C X * ‖D X‖^2) volume ∧
      2 * expect D C ≤ expect A (fun X ↦ C X^2)/r^2 +
        r^2 * normSq (fun X ↦ D X / A X * D X) := by
  have h1 := ((position_int ha).mp hc).div_const (r^2)
  have h2 := (normSq_int hq).const_mul (r^2)
  have hu := h1.add h2
  have he : ∀ᵐ X, 2 * (C X * ‖D X‖^2) ≤
      (C X^2*‖A X‖^2)/r^2 + r^2 * ‖D X/A X*D X‖^2 :=
    hz.mono fun X hx ↦ log_young hr hx _ _
  have hi : Integrable (fun X ↦ C X * ‖D X‖^2) volume := by
    refine hu.mono_nonneg (hm.aestronglyMeasurable.mul (normSq_int hd).aestronglyMeasurable)
      (ae_of_all _ fun X ↦ mul_nonneg (hn _) (sq_nonneg _)) ?_
    exact he.mono fun X hx ↦ (le_mul_of_one_le_left (mul_nonneg (hn X) (sq_nonneg _))
      one_le_two).trans hx
  refine ⟨hi,?_⟩
  unfold expect normSq
  rw [← integral_const_mul,← integral_div,← integral_const_mul (r^2),← integral_add h1 h2]
  exact integral_mono_ae (hi.const_mul _) hu he

end CoulombBEC
