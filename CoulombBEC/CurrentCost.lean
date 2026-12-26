module

public import CoulombBEC.CurrentPoint

/-!
# Integration of the field test against the current
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate
variable {b : Box} {F : FieldFn b.N} {ψ : Amp b.N} {t : Finset Wave} {c : Wave → ℝ} {P : ℝ}

theorem expect_neg {N : ℕ} (F : FieldFn N) (f : Torus N → ℝ) :
    expect F (fun X ↦ -f X) = -expect F f := by simp [expect,integral_neg]

variable (k : FieldTest b F t c)

def FieldTest.derivative (i : Fin b.N) (a : Fin 3) :=
  -(∑ j, pairing F (k.deriv i (j,a)) (kernelValue t (waveD b.side a (switched b.side c)) i j))

theorem FieldTest.derivative_cost (hF : RealWave F ψ)
    (ht : underRadius b.side P t) (hP : 0 < P) (hz : 0 ∉ t)
    (hc : ∀ q ∈ t, c q^2 ≤ green b.side q) (i : Fin b.N) (a : Fin 3) :
    let B := waveD b.side a c
    let W := waveD b.side a (switched b.side c)
    k.derivative i a ≤ 3 * k.row B i + 3 * k.row W i +
      3 * (b.volume * modeBudget P / b.N) *
        (expect F (fun X ↦ ‖fieldValue t c i X‖^2) +
          expect F (fun X ↦ ‖fieldValue t B i X‖^2)) := by
  intro B W
  let g (j : Fin b.N) (X : Torus b.N) :=
    (conj (k.deriv i (j,a) X) * kernelValue t W i j X).re
  have hg (j : Fin b.N) : Continuous (g j) := by
    have hd : Continuous (fun X ↦ conj (k.deriv i (j,a) X)) := ((k.cut i).obs.cont.2 _).star
    exact Complex.continuous_re.comp (hd.mul (kernelValue_cont t W i j))
  have hv := (fieldValue_cont t c i).norm.pow 2
  have hw := (fieldValue_cont t B i).norm.pow 2
  change -(∑ j, expect F (g j)) ≤ _
  erw [← expect_sum hF.lp univ (f := g) (fun j _ ↦ hg j),← expect_neg,FieldTest.row,
    FieldTest.row,← expect_scale,← expect_scale,← expect_add hF.lp
      (continuous_const.mul (k.row_cont B i)) (continuous_const.mul (k.row_cont W i)),
    ← expect_add hF.lp hv hw,← expect_scale,← expect_add hF.lp
      ((continuous_const.mul (k.row_cont B i)).add (continuous_const.mul (k.row_cont W i)))
      (continuous_const.mul (hv.add hw))]
  apply expect_mono hF.lp (continuous_finsetSum _ (fun j _ ↦ hg j)).neg
    (((continuous_const.mul (k.row_cont B i)).add (continuous_const.mul (k.row_cont W i))).add
      (continuous_const.mul (hv.add hw)))
  intro X
  have hh := sum_le_sum (s := univ) fun j _ ↦ k.entry ht hP hz hc i j a X
  simpa only [g,B,W,Pi.add_apply,Pi.mul_apply,Pi.pow_apply,Pi.neg_apply,sum_neg_distrib,
    ← mul_sum,sum_add_distrib,sum_ite_eq',mem_univ,ite_true] using hh

theorem FieldTest.load_cost (hF : RealWave F ψ)
    (ht : underRadius b.side P t) (hP : 0 < P) (hz : 0 ∉ t)
    (hc : ∀ q ∈ t, c q^2 ≤ green b.side q) (i : Fin b.N) :
    oscillatorLoad b.side t c * pairing F (k.value i) (fun _ ↦ 1) ≤
    b.volume * modeBudget P / b.N * expect F (fun X ↦ ‖fieldValue t c i X‖^2) := by
  have hm := oscillatorLoad_bound b ht hP hz hc
  have hn := b.num_pos
  have := b.vol_pos
  have := modeBudget_pos hP
  simp only [pairing,mul_one,Complex.conj_re,← expect_scale]
  apply expect_mono hF.lp
    (continuous_const.mul (Complex.continuous_re.comp (k.cut i).obs.cont.1))
    (continuous_const.mul ((fieldValue_cont t c i).norm.pow 2))
  intro X
  refine (le_abs_self _).trans ?_
  simp only [Pi.mul_apply,Pi.pow_apply,Function.comp_apply]
  rw [abs_mul]
  refine (mul_le_mul hm (Complex.abs_re_le_norm _) (abs_nonneg _) ((abs_nonneg _).trans hm)).trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ hn]
  linear_combination (b.volume * modeBudget P)*((k.cut i).norm_product X)

end CoulombBEC
