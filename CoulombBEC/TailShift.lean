module

public import CoulombBEC.SiteShift

/-!
# Exceptional weights at two different particle locations
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory

namespace CoulombBEC

variable {M δ : ℝ}

theorem exceptional_nonneg (M : ℝ) (z : ℂ) : 0 ≤ exceptional M z :=
  mul_nonneg (div_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))) (sq_nonneg _)

theorem exceptional_le (hM : 0 < M) (z : ℂ) : exceptional M z ≤ ‖z‖ ^ 2 :=
  mul_le_of_le_one_left (sq_nonneg _)
    ((div_le_one (by positivity : 0 < M^2 + ‖z‖^2)).mpr (le_add_of_nonneg_left (sq_nonneg _)))

theorem exceptional_triple (hM : 0 < M) {x y : ℂ} (h : ‖x‖ ≤ 3*‖y‖) :
    exceptional M x ≤ 81 * exceptional M y := by
  have ha : ‖x‖^2 ≤ 9 * ‖y‖^2 := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2]
  have hb : ‖x‖^2 / (M^2 + ‖x‖^2) ≤ 9 * (‖y‖^2 / (M^2 + ‖y‖^2)) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg M),
      mul_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖y‖)]
  exact (mul_le_mul hb ha (sq_nonneg _) (by positivity)).trans_eq (by unfold exceptional;ring)

theorem exceptional_sum (hM : 0 < M) (x y z : ℂ) :
    exceptional M (x + Complex.I*y + z) ≤
      81 * (exceptional M x + exceptional M y + ‖z‖^2) := by
  have hh := (norm_add_le (x+Complex.I*y) z).trans
    (add_le_add (norm_add_le x (Complex.I*y)) le_rfl)
  rw [norm_mul,Complex.norm_I,one_mul] at hh
  have ha := exceptional_nonneg M x
  have hb := exceptional_nonneg M y
  by_cases hx : ‖x+Complex.I*y+z‖ ≤ 3*‖x‖
  · linarith only [exceptional_triple hM hx,hb,sq_nonneg ‖z‖]
  by_cases hy : ‖x+Complex.I*y+z‖ ≤ 3*‖y‖
  · linarith only [exceptional_triple hM hy,ha,sq_nonneg ‖z‖]
  have hz : ‖x+Complex.I*y+z‖ ≤ 3*‖z‖ := by linarith only [hh,hx,hy]
  linarith only [exceptional_triple hM hz,exceptional_le hM z,ha,hb]

theorem exceptional_split (hM : 0 < M) (hδ : 0 < δ) (x : ℂ) :
    ‖x‖^2 ≤ δ * M^2 + (1+1/δ) * exceptional M x := by
  by_cases hu : ‖x‖^2 ≤ δ*M^2
  · exact le_add_of_le_of_nonneg hu (mul_nonneg (by positivity) (exceptional_nonneg _ _))
  refine le_add_of_nonneg_of_le (by positivity) ?_
  rw [exceptional,← mul_assoc]
  apply le_mul_of_one_le_left (sq_nonneg _)
  rw [← mul_div_assoc,one_le_div (by positivity)]
  field_simp
  linarith only [hu]

end CoulombBEC
