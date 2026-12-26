module

public import CoulombBEC.ChartAlgebra

/-!
# Smoothness of finite formulas in the physical chart
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open scoped ContDiff

variable {N : ℕ} {ℓ : ℝ} {ι : Type} {s : Finset ι} {V : ι → Torus N → ℝ}
    {F : Torus N → ℝ}

theorem BoxSmooth.finSum (hv : ∀ i ∈ s, BoxSmooth ℓ (V i)) :
    BoxSmooth ℓ (fun X ↦ ∑ i ∈ s, V i X) := by
  rw [show (fun X ↦ ∑ i ∈ s, V i X) = ∑ i ∈ s, V i by funext X; simp only [Finset.sum_apply]]
  exact BoxSmooth.sum hv

theorem BoxSmooth.finProd (hv : ∀ i ∈ s, BoxSmooth ℓ (V i)) :
    BoxSmooth ℓ (fun X ↦ ∏ i ∈ s, V i X) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact .const _ _
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (hv _ (mem_insert_self _ _)).mul (ih fun j hj ↦ hv _ (mem_insert_of_mem hj))

theorem BoxSmooth.inv (hv : BoxSmooth ℓ F) (hn : ∀ X, F X ≠ 0) :
    BoxSmooth ℓ (fun X ↦ (F X)⁻¹) :=
  ContDiff.inv hv (fun x ↦ hn (wrap ℓ x))

theorem BoxSmooth.sqrt (hv : BoxSmooth ℓ F) (hn : ∀ X, 0 < F X) :
    BoxSmooth ℓ (fun X ↦ Real.sqrt (F X)) :=
  ContDiff.sqrt hv (fun x ↦ (hn (wrap ℓ x)).ne')

theorem BoxSmooth.d_finSum (hv : ∀ i ∈ s, BoxSmooth ℓ (V i)) (hl : 0 < ℓ) (a : Axis N)
    (X : Torus N) : axisD ℓ a (fun X ↦ ∑ i ∈ s, V i X) X = ∑ i ∈ s, axisD ℓ a (V i) X := by
  have he := congrFun (BoxSmooth.d_sum hv hl a) X
  rw [show (fun X ↦ ∑ i ∈ s, V i X) = ∑ i ∈ s, V i by funext Y; simp only [Finset.sum_apply]]
  simpa only [Finset.sum_apply] using he

theorem BoxSmooth.d_inv (hv : BoxSmooth ℓ F) (hl : 0 < ℓ) (hn : ∀ X, F X ≠ 0)
    (a : Axis N) (X : Torus N) :
    axisD ℓ a (fun Y ↦ (F Y)⁻¹) X = -axisD ℓ a F X / F X ^ 2 := by
  have hd := ((hv.slope hl a X).inv (by simp [disp_zero,hn])).deriv
  simp only [disp_zero,add_zero] at hd
  exact hd

theorem BoxSmooth.d_sqrt (hv : BoxSmooth ℓ F) (hl : 0 < ℓ) (hn : ∀ X, 0 < F X)
    (a : Axis N) (X : Torus N) :
    axisD ℓ a (fun Y ↦ Real.sqrt (F Y)) X = axisD ℓ a F X / (2 * Real.sqrt (F X)) := by
  simpa [axisD,disp_zero] using ((hv.slope hl a X).sqrt (by
    simp only [disp_zero,add_zero]; exact (hn X).ne')).deriv

end CoulombBEC
