module

public import CoulombBEC.WeightedHeat
public import CoulombBEC.MovingFloor

/-!
# A uniform short-time bound for exponentially weighted heat steps
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ ε s : ℝ} {U W : Torus N → ℝ} {F : ℝ → FieldFn N}

structure HeatArc (ℓ : ℝ) (F : ℝ → FieldFn N) : Prop where
  smooth : ∀ s, BoxSmooth ℓ (F s)
  cont : Continuous (Function.uncurry F)
  laplace : Continuous (Function.uncurry (fun s ↦ boxLaplace ℓ (F s)))
  derivative : ∀ s X, HasDerivAt (fun r ↦ F r X) (boxLaplace ℓ (F s) X) s

theorem HeatArc.slope (hf : HeatArc ℓ F) (hu : BoxSmooth ℓ U) (hw : BoxSmooth ℓ W)
    (hl : 0 < ℓ) (s : ℝ) :
    HasDerivAt (fun r ↦ normSq (heatWeight U W F r))
      (2 * (-(∫ X, dirDensity ℓ (heatWeight U W F s) X) -
        expect (heatWeight U W F s) (W - realDir ℓ (movingTest U W s)))) s := by
  have h := heatWeight_derivative (hu.cont hl) (hw.cont hl) hf.cont hf.laplace hf.derivative s
  let T := movingTest U W s
  let H := heatWeight U W F s
  have ht := moving_smooth hu hw s
  have hh : BoxSmooth ℓ H := ht.weight (hf.smooth _)
  have hg : BoxSmooth ℓ (boxLaplace ℓ (F s)) :=
    BoxSmooth.sum fun a _ ↦ ((hf.smooth _).d a).d a
  have hi : Integrable (fun X ↦ (conj (H X) * weightedWave T (boxLaplace ℓ (F s)) X).re)
      volume :=
    cont_int (Complex.continuous_re.comp ((continuous_star.comp (hh.cont hl)).mul
      ((ht.weight hg).cont hl)))
  have hj := expect_int (hh.form_domain hl).1 (hw.cont hl)
  change HasDerivAt _ (∫ X, 2 * ((conj (H X) * weightedWave T (boxLaplace ℓ (F s)) X).re -
      W X * ‖H X‖^2)) s at h
  rw [integral_const_mul,integral_sub hi hj] at h
  change HasDerivAt _ (2*((∫ X, (conj (weightedWave T (F s) X) *
    weightedWave T (boxLaplace ℓ (F s)) X).re) - expect H W)) s at h
  rw [weighted_laplace ht (hf.smooth s) hl] at h
  change HasDerivAt _ (2 * (-(∫ X, dirDensity ℓ H X) - expect H (fun X ↦ W X - realDir ℓ T X))) s
  rw [expect_sub (hh.form_domain hl).1 (hw.cont hl) (ht.real_cont hl),
    show -(∫ X, dirDensity ℓ H X) - (expect H W - expect H (realDir ℓ T)) =
      expect H (realDir ℓ T) - (∫ X, dirDensity ℓ H X) - expect H W by ring]
  exact h

theorem HeatArc.over_interval {δ : ℝ} (hF : HeatArc ℓ F)
    (hu : BoxSmooth ℓ U) (hw : BoxSmooth ℓ W) (hl : 0 < ℓ) (hs : s ∈ Set.Icc 0 δ)
    (hf : ∀ t ∈ Set.Icc 0 δ, TestFloor ℓ 0 (W - realDir ℓ (movingTest U W t))) :
    normSq (heatWeight U W F s) ≤ normSq (weightedWave U (F 0)) := by
  let A := fun t ↦ normSq (heatWeight U W F t)
  have ha : AntitoneOn A (Set.Icc 0 δ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc ..)
      (fun t _ ↦ (hF.slope hu hw hl t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hF.slope hu hw hl t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have hg := (hf t (interior_subset ht)).2 _ ((moving_smooth hu hw t).weight (hF.smooth t))
    unfold A
    rw [(hF.slope hu hw hl t).deriv]
    change 0 * normSq (heatWeight U W F t) ≤ (∫ X, dirDensity ℓ (heatWeight U W F t) X) +
      expect (heatWeight U W F t) (W - realDir ℓ (movingTest U W t)) at hg
    linarith only [hg]
  have hb := ha (Set.left_mem_Icc.mpr (hs.1.trans hs.2)) hs hs.1
  simpa only [A,heatWeight,movingTest,zero_smul,sub_zero] using hb

theorem TestFloor.heat_step (h : TestFloor ℓ ε (W - realDir ℓ U)) (he : 0 < ε)
    (hu : BoxSmooth ℓ U) (hw : BoxSmooth ℓ W) (hl : 0 < ℓ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Set.Icc 0 δ, ∀ F : ℝ → FieldFn N, HeatArc ℓ F →
      normSq (heatWeight U W F s) ≤ normSq (weightedWave U (F 0)) := by
  obtain ⟨δ,hδ,hf⟩ := h.start_move he hu hw hl
  exact ⟨δ,hδ,fun _ hs _ hF ↦ hF.over_interval hu hw hl hs hf⟩

end CoulombBEC
