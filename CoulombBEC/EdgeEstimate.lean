module

public import CoulombBEC.EdgeWeight

/-!
# A single uniform bound for the endpoint contribution
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {p : Wave} {δ R ε : ℝ} {i j : Fin b.N} {X : Torus b.N}

namespace SmallBand
variable (h : SmallBand b.side R ε p)
include h

theorem compress_far (hn : i ≠ j) (hx : R < sep b.side i j X) (a : Axis b.N) :
    compress b.side (closeFlow b R ε p (i,j)) a X = 0 := by
  refine compress_zero (h.flow_off X _ (by simp [pairSet,hn]) ?_) _ _
  exact fun he ↦ hx.not_ge ((nearSet_family _ _ _ _ _ he).2)

theorem pair_far (hn : i ≠ j) (hx : R < sep b.side i j X) (a : Three) :
    pairDefect b R R ε p i j a X = 0 := by
  have hy : R < sep b.side j i X := by rw [sep_swap b.side i j X]; exact hx
  rw [pairDefect,h.compress_far hn hx,h.compress_far hn.symm hy,
    h.raw_off (i:=i) (j:=j) (X:=X) (fun he ↦ hx.not_ge he.2)]
  ring

theorem pair_cost (hp : p ≠ 0) (hX : Clearance b.side ε X) (hn : i ≠ j) (a : Three) :
    ‖pairDefect b R R ε p i j a X‖ ≤
      edgeCost (radius b.side p) * stressScale b p * edgeWeight b.side R i j X := by
  have hf := stressScale_nn b p
  have hv := edgeWeight_nn b.side R i j X
  have ht := edgeCost_nn b.side p
  have hs := radius_nonneg b.side p
  by_cases hx : sep b.side i j X ≤ R
  · have hi := hX.interior h.small hn
    have hr := h.small.trans hi
    by_cases he : sep b.side i j X ≤ R/4 ∧ isolation b.side 0 i j X < 1/2 ∧
        isolation b.side 0 j i X < 1/2
    · have hh : OpenShell b.side R ε i j X := ⟨h.toCutBand,hn,hi,by linarith [he.1,h.pos]⟩
      have hg := he.2
      rw [← hX.unmask b.side_pos h.small i j,← hX.unmask b.side_pos h.small j i] at hg
      have hk : innerCost * radius b.side p ≤ edgeCost (radius b.side p) :=
        le_add_of_nonneg_right outerCost_nn
      refine (h.pair_inner h hh hh hg.1 hg.2 a).trans ?_
      rw [div_eq_mul_inv,mul_right_comm innerCost]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hk hf) (edge_ball hr hx)
        (inv_nonneg.mpr hr.le) (mul_nonneg ht hf)
    have hk : outerCost ≤ edgeCost (radius b.side p) :=
      le_add_of_nonneg_left (mul_nonneg innerCost_nn hs)
    refine (h.pair_outer h hp hn hr hx a).trans ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hk hf) (edge_outer hr hx he)
      (inv_nonneg.mpr (sq_nonneg _)) (mul_nonneg ht hf)
  rw [h.pair_far hn (not_le.mp hx),norm_zero]
  positivity

end SmallBand

end CoulombBEC
