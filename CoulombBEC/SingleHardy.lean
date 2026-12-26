module

public import CoulombBEC.HardyEstimate

/-!
# A one-centre bound for every labelled form-domain vector
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ R ε : ℝ} {i j : Fin N} {F : FieldFn N} {P : Three → FieldFn N}

theorem regular_limit (ℓ R : ℝ) (z : Site) :
    Tendsto (fun n : ℕ ↦ regularWeight R (1/((n:ℝ)+1)) (siteRadius ℓ z))
      atTop (𝓝 (ballKernel ℓ R 0 z)) := by
  unfold ballKernel regularWeight ballPower
  by_cases hr : siteRadius ℓ z ∈ Set.Ioc 0 R
  · simp only [Set.indicator_of_mem hr,pow_zero,one_div]
    have ht : Tendsto (fun n : ℕ ↦ ((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
      by simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ ↦ 1/((n:ℝ)+1)) atTop (𝓝 0))
    simpa using (tendsto_const_nhds.add ht).inv₀
      (show siteRadius ℓ z^2 + 0 ≠ 0 by
        rw [add_zero]; exact pow_ne_zero _ hr.1.ne')
  simp [hr]

theorem hardy_single_jet (hl : 0 < ℓ) (hr : 0 < R) (hs : R < ℓ/2) (hε : 0 < ε)
    (h : i ≠ j) (a : Three) :
    ScalarJet ℓ (i,a) (fun X ↦ hardyVector R ε (liftPair ℓ i j X) a)
      (fun X ↦ hardyPartial R ε a (liftPair ℓ i j X)) := by
  have hc : Continuous (fun x ↦ hardyVector R ε x a) := by
    simp only [hardyVector,hardyScale,lipRamp,PiLp.smul_apply,smul_eq_mul]
    fun_prop (disch := intro x; positivity)
  have hd : Continuous (hardyPartial R ε a) := by
    unfold hardyPartial hardyScale hardySlope lipRamp
    fun_prop (disch := intro x; positivity)
  exact short_jet hl hs h hc hd
    (fun x hx ↦ by rw [hardyVector_zero hr ε hx]; rfl)
    (fun _ hx ↦ hardyPartial_zero hr ε a hx) (hardyPartial_deriv hr hε a)

theorem regular_point (hr : 0 < R) (he : 0 < ε) (y : Space) :
    regularWeight R ε ‖y‖ ≤
      (∑ a, (2*hardyPartial R ε a y - (hardyVector R ε y a)^2)) + 12/R^2 := by
  have hc : innerCount R ‖y‖ ≤ 1 := by
    by_cases hy : ‖y‖ ∈ Set.Ioc 0 R <;> simp [innerCount,hy]
  rw [sum_sub_distrib,← mul_sum,coord_sum_sq]
  have hh := (hardy_lower hr he y).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ 6/R^2)))
  linear_combination 2 * hh + hardy_vector_sq hr he y

theorem regular_pair (hl : 0 < ℓ) (hr : 0 < R) (hs : R < ℓ/2) (he : 0 < ε)
    (h : i ≠ j) (hf : ∀ a, Derivative (axisLine ℓ (i,a)) F (P a)) :
    let r := fun X ↦ regularWeight R ε (siteRadius ℓ (relativeSite i j X))
    Integrable (fun X ↦ r X * ‖F X‖^2) volume ∧
      expect F r ≤ 4*(∑ a, normSq (P a)) + 12/R^2*normSq F := by
  intro r
  let D := fun a X ↦ (2*hardyPartial R ε a (liftPair ℓ i j X) -
    hardyVector R ε (liftPair ℓ i j X) a ^ 2)*‖F X‖^2
  have hd : Integrable (fun X ↦ ∑ a, D a X) volume ∧
      (∫ X, ∑ a, D a X) ≤ ∑ a, 4*normSq (P a) :=
    integral_cap_sum (fun a _ ↦ (hardy_single_jet hl hr hs he h a).estimate (hf a))
  have hm := normSq_int (hf 0).1
  have hb := hm.const_mul (12/R^2)
  have hu : Measurable (regularWeight R ε) :=
    (show Measurable (fun t : ℝ ↦ (t^2+ε)⁻¹) by fun_prop).indicator measurableSet_Ioc
  have hv : Measurable r := hu.comp ((siteRadius_cont ℓ).measurable.comp
    ((continuous_site i).sub (continuous_site j)).measurable)
  have hx (X) : r X * ‖F X‖^2 ≤ (∑ a, D a X) + 12/R^2 * ‖F X‖^2 := by
    simpa only [r,D,liftPair,lift_norm hl,add_mul,sum_mul] using
      mul_le_mul_of_nonneg_right (regular_point hr he (liftPair ℓ i j X)) (sq_nonneg ‖F X‖)
  have hi := (hd.1.add hb).mono_nonneg (hv.aestronglyMeasurable.mul hm.aestronglyMeasurable)
    (ae_of_all _ fun X ↦ mul_nonneg (regularWeight_nn _ he _) (sq_nonneg _)) (ae_of_all _ hx)
  refine ⟨hi,(integral_mono hi (hd.1.add hb) hx).trans ?_⟩
  erw [integral_add hd.1 hb,integral_const_mul,mul_sum]
  exact add_le_add hd.2 le_rfl

theorem single_hardy (hl : 0 < ℓ) (hr : 0 < R) (hs : R < ℓ/2)
    (h : i ≠ j) (hf : ∀ a, Derivative (axisLine ℓ (i,a)) F (P a)) :
    Integrable (fun X ↦ ballKernel ℓ R 0 (relativeSite i j X)*‖F X‖^2) volume ∧
      expect F (fun X ↦ ballKernel ℓ R 0 (relativeSite i j X)) ≤
        4*(∑ a, normSq (P a)) + 12/R^2*normSq F := by
  have hu (n : ℕ) := regular_pair hl hr hs (show 0 < 1/((n:ℝ)+1) by positivity) h hf
  have hm := (ballKernel_meas ℓ R 0).comp ((continuous_site i).sub (continuous_site j)).measurable
  exact fatou_upper (fun n ↦ (hu n).1)
    (fun n _ ↦ mul_nonneg (regularWeight_nn _ (by positivity) _) (sq_nonneg _))
    (fun n ↦ (hu n).2) (hm.aestronglyMeasurable.mul (normSq_int (hf 0).1).aestronglyMeasurable)
    (fun _ ↦ mul_nonneg (ballKernel_nn _ _ _ _) (sq_nonneg _))
    (fun X ↦ (regular_limit ℓ R (relativeSite i j X)).mul_const _)

end CoulombBEC
