module

public import CoulombBEC.TwoClouds
public import CoulombBEC.LocalBump

/-!
# Finite-range positive part of the Green differences after one or two averages
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

attribute [local instance] site_neg_invariant
variable {b : Box} {ℓ R : ℝ} {U V : Site → ℝ}

theorem reached_mono {s : ℝ} {x y : Site}
    (h : siteRadius ℓ y ≤ s → siteRadius ℓ x ≤ R) :
    reached ℓ s y ≤ reached ℓ R x := by
  by_cases hy : siteRadius ℓ y ≤ s
  · simp [reached,hy,h hy]
  rw [reached,ite_eq_right hy]
  exact reached_nn _ _ _

theorem cloudPDF_ne {x : Site} (hr : 0 < R) (hx : cloudPDF ℓ R x ≠ 0) :
    siteRadius ℓ x < R := by
  by_contra! he
  exact hx (by rw [cloudPDF,smearKernel,smearRad_far hr he,mul_zero])

def dropHeight (R : ℝ) := cloudHeight 1 * neutralMass R

theorem dropHeight_pos (hr : 0 < R) : 0 < dropHeight R :=
  mul_pos (cloudHeight_pos zero_lt_one) (neutralMass_pos hr)

theorem oneCloud_drop (hs : 1 < b.side/2) (hr : 0 < R) (hR : R < b.side/2)
    (x : Site) : oneCloud b.side x ≤
    siteConv (oneCloud b.side) (cloudPDF b.side R) x +
    (dropHeight R * reached b.side (R+1) x - neutralMass R / b.volume) := by
  have hg := (green_kernel zero_lt_one hs).test_loss hr hR
    (smear_pdf b.side_pos zero_lt_one hs) x
  unfold oneCloud
  rw [add_comm,← sub_le_iff_le_add,hg]
  refine sub_le_sub ?_ le_rfl
  unfold reached
  split
  · rw [mul_one]; exact loss_average b.side_pos hr hR x
  next hx => rw [mul_zero,loss_average_zero b.side_pos hr (le_of_not_ge hx)]

theorem rowCloud_drop (hs : 1 < b.side/2) (hr : 0 < R) (hR : R < b.side/2)
    (w : Bool) (x : Site) :
    rowCloud b.side w x ≤ siteConv (rowCloud b.side w) (cloudPDF b.side R) x +
    (dropHeight R * reached b.side (R+2) x - neutralMass R / b.volume) := by
  have hm (y) (hy : siteRadius b.side (x-y) < 1) :
      oneCloud b.side y ≤ siteConv (oneCloud b.side) (cloudPDF b.side R) y +
      (dropHeight R * reached b.side (R+2) x - neutralMass R / b.volume) := by
    refine (oneCloud_drop hs hr hR y).trans (add_le_add le_rfl
      (sub_le_sub (mul_le_mul_of_nonneg_left (reached_mono ?_) (dropHeight_pos hr).le) le_rfl))
    intro ht
    have hx := siteRadius_add b.side_pos (x-y) y
    rw [sub_add_cancel] at hx
    linarith
  cases w
  · exact hm x (by simp)
  have hi := cont_int (μ:=volume) (oneCloud_cont hs)
  have hv := smear_pdf b.side_pos zero_lt_one hs
  change _ ≤ siteConv (siteConv (oneCloud b.side) (cloudPDF b.side 1)) _ _ + _
  rw [siteConv_order hi hv.cont (cloudPDF_cont hr _)]
  exact hv.shift_here hi (cont_int (siteConv_cont hi (cloudPDF_cont hr _))) x
    (fun y hy ↦ hm y (cloudPDF_ne zero_lt_one hy))

end CoulombBEC
