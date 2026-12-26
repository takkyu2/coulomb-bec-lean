module

public import CoulombBEC.FieldTest

/-!
# Putting the small test weight on the kernel row through its centred square
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory

namespace CoulombBEC

variable {N : ℕ} {b : Box} {ψ : Amp b.N} {F : FieldFn b.N} {t : Finset Wave}
  {c d : Wave → ℝ} {P : ℝ}

theorem fieldValue_cont (t : Finset Wave) (c : Wave → ℝ) (i : Fin N) :
    Continuous (fieldValue t c i) := (field_observable 1 t c i).cont.1

theorem kernelValue_cont (t : Finset Wave) (c : Wave → ℝ) (i j : Fin N) :
    Continuous (kernelValue t c i j) := (trig_observable 1 t (transfer i j) c).cont.1

theorem row_absorb {n w L x A r z : ℝ}
    (_hn : 0 ≤ n) (hw : 0 ≤ w) (hL : 0 ≤ L) (hx : 0 ≤ x)
    (hz : n^2 * x ≤ z^2) (hu : (n*x)^2 ≤ z^2)
    (hr : r ≤ w*L) :
    n*w*(x*(A + n*r)) ≤ A^2 + w^2 * (1+L) * z^2 := by
  have ha : n*w*x*A ≤ A^2 + (n*x)^2*w^2 := by
    nlinarith only [sq_nonneg (A-n*x*w),sq_nonneg A,sq_nonneg (n*x*w)]
  linear_combination ha + w^2*hu + n^2*w*x*hr + w^2*L*hz

variable (k : FieldTest b F t c)

theorem FieldTest.row_point (ht : underRadius b.side P t) (hP : 0 < P) (hz : 0 ∉ t)
    (hd : ∀ q ∈ t, |d q| ≤ 1) (i : Fin b.N) (X : Torus b.N) :
    b.N * b.volume * (k.weight i X * ∑ j, ‖kernelValue t d i j X‖^2) ≤
    ‖centredLag b P t d i X‖^2 + b.volume^2 * (1+modeBudget P) * ‖fieldValue t c i X‖^2 := by
  have hr : lag t d 0 ≤ b.volume * modeBudget P :=
    (le_abs_self _).trans ((lag_abs t d hd 0).trans (ht.card b.side_pos hP hz))
  have hs := (k.cut i).nonneg X
  have hx := mul_le_mul_of_nonneg_left (Complex.re_le_norm (centredLag b P t d i X))
    (mul_nonneg (mul_nonneg b.num_pos.le b.vol_pos.le) hs)
  rw [centredLag_eq ht d]
  linear_combination hx + row_absorb b.num_pos.le b.vol_pos.le (modeBudget_pos hP).le
    hs ((k.cut i).limit X) ((k.cut i).small_sq X) hr (A := ‖centredLag b P t d i X‖)

def FieldTest.row (d : Wave → ℝ) (i : Fin b.N) :=
  expect F (fun X ↦ k.weight i X * ∑ j, ‖kernelValue t d i j X‖^2)

theorem FieldTest.row_cont (d : Wave → ℝ) (i : Fin b.N) :
    Continuous (fun X ↦ k.weight i X * ∑ j, ‖kernelValue t d i j X‖^2) :=
  (k.cut i).cont.mul (continuous_finsetSum _ fun j _ ↦ (kernelValue_cont t d i j).norm.pow 2)

def weightedRowCost (P : ℝ) := lagCost P + (1+modeBudget P) * electricCost P

theorem FieldTest.rows (h : Ground b ψ) (hF : RealWave F ψ) (hl : 1 ≤ b.side)
    (hd : 1 ≤ b.density) (ht : underRadius b.side P t) (hP : 0 < P)
    (hz : 0 ∉ t) (hc : ∀ q ∈ t, c q^2 ≤ green b.side q)
    (hv : ∀ q ∈ t, |d q| ≤ 1) :
    ∑ i, k.row d i ≤ (b.N:ℝ)*b.volume^2 * weightedRowCost P := by
  have hh (i : Fin b.N) :
      (b.N:ℝ)*b.volume * k.row d i ≤
        expect F (fun X ↦ ‖centredLag b P t d i X‖^2) +
        b.volume^2 * (1+modeBudget P) * expect F (fun X ↦ ‖fieldValue t c i X‖^2) := by
    have hy : Continuous (centredLag b P t d i) := fieldValue_cont _ _ _
    have hm := expect_mono hF.lp (continuous_const.mul (k.row_cont d i))
      ((hy.norm.pow 2).add (continuous_const.mul ((fieldValue_cont t c i).norm.pow 2)))
      (k.row_point ht hP hz hv i)
    erw [expect_scale,expect_add hF.lp (hy.norm.pow 2)
      (continuous_const.mul ((fieldValue_cont t c i).norm.pow 2)),expect_scale] at hm
    exact hm
  have hm := sum_le_sum (s := univ) fun i _ ↦ hh i
  rw [← mul_sum,sum_add_distrib,← mul_sum,field_mean_sq hF] at hm
  have := modeBudget_pos hP
  apply (mul_le_mul_iff_right₀ (mul_pos b.num_pos b.vol_pos)).mp
  exact (hm.trans (add_le_add (h.centered_square hF hl hd ht hP hz d hv)
    (mul_le_mul_of_nonneg_left (h.electric hl hd ht hP hc) (by positivity)))).trans_eq
    (by unfold weightedRowCost;ring)

end CoulombBEC
