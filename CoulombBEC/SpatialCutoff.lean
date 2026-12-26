module

public import CoulombBEC.SeparatedBalls

/-!
# A cutoff equal to one on every source with a radius-dependent slope
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {ℓ R s : ℝ} {t : Finset Site} {x y z : Site}

theorem shade_nn (ℓ R : ℝ) (t : Finset Site) (x : Site) : 0 ≤ shade ℓ R t x :=
  sum_nonneg fun _ _ ↦ cone_nn ..

theorem shade_near (hr : 0 < R) (he : shade ℓ R t x ≠ 0) :
    ∃ z ∈ t, siteRadius ℓ (x-z) ≤ R/4 := by
  obtain ⟨z,hz,h⟩ := exists_ne_zero_of_sum_ne_zero he
  exact ⟨z,hz,cone_near hr h⟩

namespace Spaced
variable (h : Spaced ℓ R t)
include h

theorem shade_eq (hl : 0 < ℓ) (hr : 0 < R) (hz : z ∈ t) (hx : siteRadius ℓ (x-z) ≤ R) :
    shade ℓ R t x = cone R (siteRadius ℓ (x-z)) := by
  refine h.single hl hz hx fun y _ hy ↦ ?_
  exact (cone_near hr hy).trans (by linarith)

theorem shade_le (hl : 0 < ℓ) (hr : 0 < R) (x : Site) : shade ℓ R t x ≤ 1 := by
  by_cases he : shade ℓ R t x = 0
  · rw [he]; norm_num
  obtain ⟨z,hz,hx⟩ := shade_near hr he
  rw [h.shade_eq hl hr hz (hx.trans (by linarith))]
  exact cone_le ..

theorem shade_hits (hl : 0 < ℓ) (hr : 8 ≤ R) (x : Site) :
    shade ℓ R t x * hitsNear ℓ 1 t x = hitsNear ℓ 1 t x := by
  by_cases he : hitsNear ℓ 1 t x = 0
  · rw [he,mul_zero]
  obtain ⟨z,hz,hx⟩ := exists_ne_zero_of_sum_ne_zero he
  have hv : siteRadius ℓ (x-z) ≤ 1 := le_of_not_gt (fun ht ↦ hx (ite_eq_right (not_le.mpr ht)))
  rw [h.shade_eq hl (by linarith) hz (hv.trans (by linarith)),cone_inside hr hv,one_mul]

theorem shade_slope (hl : 0 < ℓ) (hr : 0 < R) (x y : Site) :
    shade ℓ R t x - shade ℓ R t y ≤ 8/R * siteRadius ℓ (x-y) := by
  by_cases he : shade ℓ R t x = 0
  · rw [he,zero_sub]
    exact le_trans (neg_nonpos.mpr (shade_nn ..))
      (mul_nonneg (div_pos (by norm_num) hr).le (radius_nn hl _))
  obtain ⟨z,hz,hx⟩ := shade_near hr he
  rw [h.shade_eq hl hr hz (hx.trans (by linarith))]
  have ha := siteRadius_sub hl y z x
  rw [radius_flip ℓ y x,radius_flip ℓ z x,add_comm] at ha
  have hb := cone_slope hr (radius_nn hl _) ha
  exact le_trans (sub_le_sub le_rfl (single_le_sum
    (f:=fun u ↦ cone R (siteRadius ℓ (y-u))) (fun _ _ ↦ cone_nn ..) hz)) hb

end Spaced

end CoulombBEC
