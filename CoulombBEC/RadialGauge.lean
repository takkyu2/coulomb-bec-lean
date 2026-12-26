module

public import CoulombBEC.CosineShift
public import CoulombBEC.Phase

/-!
# A two-component diamagnetic estimate by finite differences
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

def pairRadius (a b : ℂ) := Real.sqrt (‖a‖^2 + ‖b‖^2)

theorem pairRadius_nn (a b : ℂ) : 0 ≤ pairRadius a b := Real.sqrt_nonneg _

theorem pairRadius_sq (a b : ℂ) : pairRadius a b ^ 2 = ‖a‖^2 + ‖b‖^2 :=
  Real.sq_sqrt (by positivity)

theorem pairRadius_triangle (a b c d : ℂ) :
    pairRadius a b ≤ pairRadius (a-c) (b-d) + pairRadius c d := by
  have hp := pairRadius_nn (a-c) (b-d)
  have hq := pairRadius_nn c d
  have hs : ‖a-c‖*‖c‖ + ‖b-d‖*‖d‖ ≤ pairRadius (a-c) (b-d) * pairRadius c d := by
    apply le_of_sq_le_sq _ (mul_nonneg hp hq)
    rw [mul_pow,pairRadius_sq,pairRadius_sq]
    nlinarith only [sq_nonneg (‖a-c‖*‖d‖ - ‖b-d‖*‖c‖)]
  apply le_of_sq_le_sq _ (add_nonneg hp hq)
  rw [pairRadius_sq,add_sq,pairRadius_sq,pairRadius_sq]
  have ha := pow_le_pow_left₀ (norm_nonneg a) (show ‖a‖ ≤ ‖a-c‖ + ‖c‖ by simpa using norm_add_le (a-c) c) 2
  have hb := pow_le_pow_left₀ (norm_nonneg b) (show ‖b‖ ≤ ‖b-d‖ + ‖d‖ by simpa using norm_add_le (b-d) d) 2
  linarith only [ha,hb,hs]

theorem pairRadius_diff (a b c d : ℂ) :
    |pairRadius a b - pairRadius c d| ≤ pairRadius (a-c) (b-d) := by
  have ht : pairRadius (c-a) (d-b) = pairRadius (a-c) (b-d) := by
    rw [pairRadius,pairRadius,norm_sub_rev c a,norm_sub_rev d b]
  have he := pairRadius_triangle c d a b
  rw [ht] at he
  exact abs_le.mpr ⟨by linarith only [he],sub_le_iff_le_add.mpr (pairRadius_triangle a b c d)⟩

def rotateFirst (u a b : ℂ) (t : ℝ) := a + Complex.I * t * (conj u * b)
def rotateSecond (u a b : ℂ) (t : ℝ) := b + Complex.I * t * (u * a)

theorem rotated_radius (u a b : ℂ) (t : ℝ) :
    pairRadius (rotateFirst u a b t) (rotateSecond u a b t)^2 =
      (1 + t^2 * ‖u‖^2) * pairRadius a b ^ 2 := by
  rw [pairRadius_sq,pairRadius_sq]
  simp only [rotateFirst,rotateSecond,complex_sq_re_im,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.add_re,Complex.add_im]
  ring

theorem rotated_diff (u a b : ℂ) (t : ℝ) :
    |pairRadius (rotateFirst u a b t) (rotateSecond u a b t) - pairRadius a b| ≤
      t^2 * ‖u‖^2 * pairRadius a b := by
  have hp := pairRadius_nn a b
  have hr := pairRadius_nn (rotateFirst u a b t) (rotateSecond u a b t)
  have hs := rotated_radius u a b t
  have hh := mul_nonneg (mul_nonneg (sq_nonneg t) (sq_nonneg ‖u‖)) (sq_nonneg (pairRadius a b))
  have hu : pairRadius a b ≤ pairRadius (rotateFirst u a b t) (rotateSecond u a b t) :=
    le_of_sq_le_sq (by linarith only [hh,hs]) hr
  rw [abs_of_nonneg (sub_nonneg.mpr hu),sub_le_iff_le_add]
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [hs,hh,sq_nonneg (t^2 * ‖u‖^2 * pairRadius a b)]

theorem radial_step {u : ℂ} {t C : ℝ} (ht : 0 < t) (hu : ‖u‖ ≤ C) (a b c d : ℂ) :
    (pairRadius c d - pairRadius a b)^2 ≤
      (1+t) * (‖c-a-Complex.I*t*(conj u*b)‖^2 + ‖d-b-Complex.I*t*(u*a)‖^2) +
        (t^4+t^3) * C^4 * (‖a‖^2+‖b‖^2) := by
  let x := pairRadius (c-rotateFirst u a b t) (d-rotateSecond u a b t)
  let y := pairRadius a b
  have hh : |pairRadius c d - pairRadius a b| ≤ x + t^2*C^2*y := by
    refine (abs_sub_le _ (pairRadius (rotateFirst u a b t) (rotateSecond u a b t)) _).trans
      (add_le_add (pairRadius_diff ..) ((rotated_diff u a b t).trans ?_))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hu 2) (sq_nonneg _)) (pairRadius_nn _ _)
  have he : (x+t^2*C^2*y)^2 ≤ (1+t)*x^2 + (t^4+t^3)*C^4*y^2 := by
    linarith only [mul_nonneg ht.le (sq_nonneg (x-t*C^2*y))]
  have hs := (pow_le_pow_left₀ (abs_nonneg _) hh 2).trans he
  simp only [x,y,sq_abs,pairRadius_sq,rotateFirst,rotateSecond,← sub_sub] at hs
  exact hs

end CoulombBEC
