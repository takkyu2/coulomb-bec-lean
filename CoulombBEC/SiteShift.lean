module

public import CoulombBEC.FieldTails
public import CoulombBEC.Sites

/-!
# Translating one label in a field with its exact self-correction
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {b : Box} {P : ℝ} {t : Finset Wave} {c : Wave → ℝ}

def cosinePart (r : Site) (c : Wave → ℝ) (p : Wave) := (waveFn (-p) r).re * c p
def sinePart (r : Site) (c : Wave → ℝ) (p : Wave) := (waveFn (-p) r).im * c p

theorem shifted_coeff (r : Site) (c : Wave → ℝ) (p : Wave) :
    cosinePart r c p ^ 2 + sinePart r c p ^ 2 = c p ^ 2 := by
  rw [cosinePart,sinePart,mul_pow,mul_pow,← add_mul,
    ← complex_sq_re_im,wave_norm,one_pow,one_mul]

def diagonalShift (t : Finset Wave) (c : Wave → ℝ) (r : Site) : ℂ :=
  ∑ p ∈ t, (1 - waveFn (-p) r) * c p

theorem label_shift (i j : Fin N) (p : Wave) (r : Site) :
    character (-transfer i j p) (place i r) =
      if j=i then 1 else waveFn (-p) r := by
  rw [character_place]
  by_cases h : j=i
  · simp [h,transfer]
  simp [h,transfer,Ne.symm h]

theorem kernel_shift (t : Finset Wave) (c : Wave → ℝ) (i j : Fin N) (X : Torus N) (r : Site) :
    kernelValue t c i j (X+place i r) =
    kernelValue t (cosinePart r c) i j X + Complex.I * kernelValue t (sinePart r c) i j X +
      if j=i then diagonalShift t c r else 0 := by
  simp only [kernelValue,trigSum,character_translate,label_shift,mul_sum,diagonalShift,
    ← sum_add_distrib,cosinePart,sinePart,Complex.ofReal_mul]
  by_cases h : j=i
  · subst j
    simp only [ite_true,transfer,sub_self,neg_zero,character_zero,← sum_add_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    linear_combination -(c p:ℂ) * Complex.re_add_im (waveFn (-p) r)
  simp only [ite_eq_right h,add_zero]
  refine sum_congr rfl fun p _ ↦ ?_
  linear_combination -(c p:ℂ) * character (-transfer i j p) X *
    Complex.re_add_im (waveFn (-p) r)

theorem field_shift (t : Finset Wave) (c : Wave → ℝ) (i : Fin N) (X : Torus N) (r : Site) :
    fieldValue t c i (X+place i r) =
    fieldValue t (cosinePart r c) i X + Complex.I * fieldValue t (sinePart r c) i X +
      diagonalShift t c r := by
  simp only [fieldValue,kernel_shift,sum_add_distrib,← mul_sum,sum_ite_eq',
    mem_univ,ite_true]

def diagonalBound (P : ℝ) := modeBudget P + shellConstant * (P+1)

theorem diagonal_bound (ht : underRadius b.side P t) (hP : 0 < P) (hz : 0 ∉ t)
    (hc : ∀ p ∈ t, c p^2 ≤ green b.side p) (r : Site) :
    ‖diagonalShift t c r‖ ≤ b.volume * diagonalBound P := by
  have hh (p) (hp : p ∈ t) : ‖(1-waveFn (-p) r)*c p‖ ≤ 1+green b.side p := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have hh := norm_sub_le (1:ℂ) (waveFn (-p) r)
    rw [norm_one,wave_norm] at hh
    refine (mul_le_mul_of_nonneg_right hh (abs_nonneg _)).trans ?_
    nlinarith only [hc p hp,sq_nonneg (|c p|-1),sq_abs (c p)]
  refine (norm_sum_le _ _).trans ((sum_le_sum hh).trans ?_)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
  exact (add_le_add (ht.card b.side_pos hP hz) (ht.coulomb b.side_pos hP)).trans_eq
    (by unfold diagonalBound Box.volume;ring)

end CoulombBEC
