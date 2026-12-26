module

public import CoulombBEC.ShellDifference
public import CoulombBEC.UnitDifference

/-!
# Uniform first differences of the full smooth periodic Hessian
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {b : Box} {p : Wave} {R ε : ℝ} {i j : Fin b.N} {X : Torus b.N}

def differenceBudget := imageBudget + 48 * ‖shellCoeff‖ * bandBudget 3

theorem differenceBudget_nn : 0 ≤ differenceBudget :=
  add_nonneg imageBudget_nn (mul_nonneg (by positivity) (bandBudget_nn _))

theorem hessian_difference (hr : 0 < R) (hs : R ≤ b.side/8) (z : Site)
    {y : Space} (hy : ‖y‖ ≤ R) (c a : Three) :
    ‖farHessian b.side R c a (z-shiftBy b.side y) - farHessian b.side R c a z‖ ≤
      differenceBudget * R * shield b.side R z := by
  let Y : Torus 2 := place 0 z
  let Z := labelStep b.side Y 1 y 1
  have h : CutBand b.side (b.side/8) R := ⟨hr,hs,le_rfl⟩
  have hn : (0:Fin 2) ≠ 1 := by decide
  have hu : relativeSite 0 1 Y = z := by simp [Y,relativeSite,hn.symm]
  have hv : relativeSite 0 1 Z = z-shiftBy b.side y := by
    rw [relativeSite,labelStep_fixed _ _ hn,labelStep_at]
    simp [Y,hn.symm]
  have hh := h.hessian_change hn c a Y
  have ht := h.hessian_change hn c a Z
  rw [hu] at hh
  rw [hv] at ht
  have hw := h.band_shift hn hy Y c a
  rw [hu] at hw
  have hi : (b.side^4)⁻¹ ≤ shield b.side R z := by
    refine le_trans ?_ (shield_tail _ _ _)
    refine le_add_of_nonneg_of_le (sq_nonneg _) ?_
    rw [← inv_pow]
    apply pow_le_pow_left₀ (inv_nonneg.mpr b.side_pos.le)
    have := b.side_pos
    field_simp
    norm_num
  rw [ht,hh,add_sub_add_comm,← mul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have hl := image_shift b.side_pos z y c a
  rw [div_eq_mul_inv] at hl
  have hg := imageBudget_nn
  have hj := bandBudget_nn 3
  have hm := shield_nn b.side R z
  refine (add_le_add (hl.trans (mul_le_mul (mul_le_mul_of_nonneg_left hy hg) hi
    (by positivity) (by positivity))) (mul_le_mul_of_nonneg_left (hw.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hy (by positivity))
        (by norm_num))) (norm_nonneg _))).trans_eq ?_
  unfold differenceBudget
  ring

end CoulombBEC
