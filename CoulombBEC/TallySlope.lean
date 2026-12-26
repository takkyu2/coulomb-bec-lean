module

public import CoulombBEC.MaskFloor

/-!
# Exact cost for sums of functions of separate labelled positions
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {b : Box} {K : ℝ} {w : Site → ℝ}

def viewSite {T : Type} (i : Fin N) (f : Site → T) (X : Torus N) := f (site X i)

theorem viewSite_other (ℓ : ℝ) {i : Fin N} {a : Axis N} (hi : i ≠ a.1)
    (f : Site → ℝ) (X : Torus N) : axisD ℓ a (viewSite i f) X = 0 := by
  rcases a with ⟨j,c⟩
  change i ≠ j at hi
  simp only [axisD,viewSite,← place_axis,site_add,site_place_ne _ hi,add_zero,deriv_const']

theorem tally_dir (hl : 0 < ℓ) (hw : ∀ i : Fin N, BoxSmooth ℓ (viewSite i w))
    (X : Torus N) :
    realDir ℓ (siteTally w) X = ∑ i, realDir ℓ (viewSite i w) X := by
  simp only [realDir]
  rw [sum_comm (f:=fun i a ↦ axisD ℓ a (viewSite i w) X ^2)]
  refine sum_congr rfl fun a _ ↦ ?_
  have he : axisD ℓ a (siteTally w) X = ∑ i, axisD ℓ a (viewSite i w) X :=
    BoxSmooth.d_finSum (V:=fun i ↦ viewSite i w) (fun i _ ↦ hw i) hl a X
  rw [he,sum_eq_single a.1 (fun i _ hi ↦ viewSite_other ℓ hi _ _) (by simp)]
  symm
  refine sum_eq_single a.1 ?_ (by simp)
  intro i _ hi
  rw [viewSite_other ℓ hi]
  norm_num

namespace RegularMask
variable (h : RegularMask b K w)
include h

theorem view_sq (i : Fin b.N) :
    viewSite i w = fun X ↦ maskAt w i X ^2 := by
  funext X
  exact (Real.sq_sqrt (h.nonneg _)).symm

theorem view_smooth (i : Fin b.N) : BoxSmooth b.side (viewSite i w) := by
  rw [h.view_sq i]
  exact (h.smooth i).sq

theorem tally_smooth : BoxSmooth b.side (siteTally (N:=b.N) w) :=
  BoxSmooth.finSum (V:=fun i ↦ viewSite i w) (s:=univ) fun i _ ↦ h.view_smooth i

theorem tally_bound (X : Torus b.N) :
    realDir b.side (siteTally w) X ≤ 2*K*siteTally w X := by
  rw [tally_dir b.side_pos h.view_smooth,siteTally,mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [h.view_sq i,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.slope i X) zero_le_two)
  rw [realDir,realDir,mul_sum]
  refine sum_le_sum fun a _ ↦ ?_
  rw [((h.smooth i).varies b.side_pos a X).squares.value]
  have hg : maskAt w i X ^2 ≤ 1/2 := (congrFun (h.view_sq i) X).symm.trans_le (h.half _)
  linarith only [mul_le_mul_of_nonneg_right hg (sq_nonneg (axisD b.side a (maskAt w i) X))]

end RegularMask

end CoulombBEC
