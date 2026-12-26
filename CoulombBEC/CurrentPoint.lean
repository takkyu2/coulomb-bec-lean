module

public import CoulombBEC.GradientKernel

/-!
# Pointwise cost of the two derivative terms in the integration by parts
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {F : FieldFn b.N} {t : Finset Wave} {c : Wave → ℝ} {P : ℝ}

theorem small_product {x y z s n w : ℝ} (hs : 0 ≤ s) (hn : 0 < n) (hw : 0 ≤ w)
    (hx : (n*s)^2 ≤ x^2) (hy : 0 ≤ y) (hz : z ≤ w) :
    s * y * z ≤ w/n * (x^2 + y^2) := by
  have hh : n*s*y ≤ x^2+y^2 := by
    nlinarith only [sq_nonneg (n*s-y),hx,sq_nonneg x,sq_nonneg y]
  refine (mul_le_mul_of_nonneg_left hz (mul_nonneg hs hy)).trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ hn]
  linear_combination w*hh

variable (k : FieldTest b F t c)

theorem FieldTest.entry (ht : underRadius b.side P t) (hP : 0 < P) (hz : 0 ∉ t)
    (hc : ∀ q ∈ t, c q^2 ≤ green b.side q) (i j : Fin b.N) (a : Fin 3) (X : Torus b.N) :
    let B := waveD b.side a c
    let B' := waveD b.side a (switched b.side c);
    -(conj (k.deriv i (j,a) X) * kernelValue t B' i j X).re ≤
    3 * (k.weight i X * ‖kernelValue t B i j X‖^2) +
    3 * (k.weight i X * ‖kernelValue t B' i j X‖^2) +
    (if j = i then 3 * (b.volume * modeBudget P / b.N) *
      (‖fieldValue t c i X‖^2 + ‖fieldValue t B i X‖^2) else 0) := by
  intro B W
  have ht' := (k.cut i).bound (j,a) X
  have hs := (k.cut i).nonneg X
  have hm : -(conj (k.deriv i (j,a) X) * kernelValue t W i j X).re ≤
      3*k.weight i X * ‖fieldDerivative b.side t c i (j,a) X‖ * ‖kernelValue t W i j X‖ := by
    refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ?_)
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right ht' (norm_nonneg _)
  have hs' : ‖kernelValue t B i j X‖ * ‖kernelValue t W i j X‖ ≤
      ‖kernelValue t B i j X‖^2 + ‖kernelValue t W i j X‖^2 := by
    nlinarith [sq_nonneg (‖kernelValue t B i j X‖ - ‖kernelValue t W i j X‖)]
  refine hm.trans ?_
  change 3*k.weight i X * ‖(if j=i then fieldValue t B i X else 0) - kernelValue t B i j X‖ *
    ‖kernelValue t W i j X‖ ≤ _
  have hw := kernel_cap b ht hP hz (c := W)
    (fun q hq ↦ field_coord_le (switched_sq (hc q hq)) a) i j X
  have hx := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (norm_sub_le (if j=i then fieldValue t B i X else 0)
      (kernelValue t B i j X)) (by positivity : 0 ≤ 3 * k.weight i X))
    (norm_nonneg (kernelValue t W i j X))
  refine hx.trans ?_
  split
  · have hu := small_product hs b.num_pos (mul_nonneg b.vol_pos.le (modeBudget_pos hP).le)
      ((k.cut i).small_sq X) (norm_nonneg (fieldValue t B i X)) hw
    linear_combination 3*hu + 3*k.weight i X*hs'
  rw [norm_zero]
  linear_combination 3*k.weight i X*hs'

end CoulombBEC
