module

public import CoulombBEC.PhysicalChart
public import CoulombBEC.AxisAlgebra

/-!
# Differential algebra in the physical chart
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open scoped ContDiff

variable {N : ℕ} {ℓ : ℝ} {𝕂 : Type} [RCLike 𝕂] {U V : Torus N → 𝕂}

theorem axisD_congr {X : Torus N} (he : U =ᶠ[𝓝 X] V) (ℓ : ℝ) (a : Axis N) :
    axisD ℓ a U =ᶠ[𝓝 X] axisD ℓ a V := by
  filter_upwards [he.eventuallyEq_nhds] with Y hy
  have ht : Continuous (fun t ↦ Y + displacement ℓ t a) := by
    refine continuous_const.add (continuous_pi fun c ↦ ?_)
    by_cases hc : c = a
    · simp only [hc,displacement,Pi.single_eq_same]; fun_prop
    simp only [displacement,Pi.single_eq_of_ne hc]; exact continuous_const
  have hh : Tendsto (fun t ↦ Y + displacement ℓ t a) (𝓝 0) (𝓝 Y) := by
    simpa [ContinuousAt,disp_zero] using ht.continuousAt (x := 0)
  exact Filter.EventuallyEq.deriv_eq (hy.comp_tendsto hh)

theorem BoxSmooth.const (ℓ : ℝ) (c : 𝕂) : BoxSmooth (N := N) ℓ (fun _ ↦ c) := contDiff_const

theorem BoxSmooth.add (hu : BoxSmooth ℓ U) (hv : BoxSmooth ℓ V) : BoxSmooth ℓ (U+V) :=
  ContDiff.add hu hv

theorem BoxSmooth.sub (hu : BoxSmooth ℓ U) (hv : BoxSmooth ℓ V) : BoxSmooth ℓ (U-V) :=
  ContDiff.sub hu hv

theorem BoxSmooth.mul (hu : BoxSmooth ℓ U) (hv : BoxSmooth ℓ V) : BoxSmooth ℓ (U*V) :=
  ContDiff.mul hu hv

theorem BoxSmooth.scale (hu : BoxSmooth ℓ U) (s : 𝕂) : BoxSmooth ℓ (s • U) :=
  (BoxSmooth.const ℓ s).mul hu

theorem BoxSmooth.sum {ι : Type*} {s : Finset ι} {F : ι → Torus N → 𝕂}
    (h : ∀ i ∈ s, BoxSmooth ℓ (F i)) : BoxSmooth ℓ (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact const ℓ 0
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj ↦ h j (mem_insert_of_mem hj))

theorem axisD_const (ℓ : ℝ) (a : Axis N) (c : 𝕂) :
    axisD ℓ a (fun _ ↦ c) = 0 := by funext X; simp [axisD]

theorem BoxSmooth.d_add (hu : BoxSmooth ℓ U) (hv : BoxSmooth ℓ V) (hl : 0 < ℓ) (a : Axis N) :
    axisD ℓ a (U+V) = axisD ℓ a U + axisD ℓ a V := by
  funext X
  exact ((hu.slope hl a X).add (hv.slope hl a X)).deriv

theorem BoxSmooth.d_sub (hu : BoxSmooth ℓ U) (hv : BoxSmooth ℓ V) (hl : 0 < ℓ) (a : Axis N) :
    axisD ℓ a (U-V) = axisD ℓ a U - axisD ℓ a V := by
  funext X
  exact ((hu.slope hl a X).sub (hv.slope hl a X)).deriv

theorem BoxSmooth.d_mul (hu : BoxSmooth ℓ U) (hv : BoxSmooth ℓ V) (hl : 0 < ℓ) (a : Axis N) :
    axisD ℓ a (U*V) = axisD ℓ a U * V + U * axisD ℓ a V := by
  funext X
  have h := ((hu.slope hl a X).mul (hv.slope hl a X)).deriv
  rw [disp_zero,add_zero] at h
  exact h

theorem BoxSmooth.d_scale (hu : BoxSmooth ℓ U) (hl : 0 < ℓ) (a : Axis N) (s : 𝕂) :
    axisD ℓ a (s • U) = s • axisD ℓ a U := by
  funext X
  exact ((hu.slope hl a X).const_mul s).deriv

theorem BoxSmooth.d_sum {ι : Type*} {s : Finset ι} {F : ι → Torus N → 𝕂}
    (h : ∀ i ∈ s, BoxSmooth ℓ (F i)) (hl : 0 < ℓ) (a : Axis N) :
    axisD ℓ a (∑ i ∈ s, F i) = ∑ i ∈ s, axisD ℓ a (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact axisD_const _ _ 0
  | @insert i s hi ih =>
    have hs := fun j hj ↦ h j (mem_insert_of_mem hj)
    rw [sum_insert hi,sum_insert hi,(h i (mem_insert_self _ _)).d_add (sum hs) hl,ih hs]

end CoulombBEC
