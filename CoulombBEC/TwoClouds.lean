module

public import CoulombBEC.AverageLoss
public import CoulombBEC.GreenAverage
public import CoulombBEC.PointGraph

/-!
# One and two normalized local averages of the periodic Green kernel
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

attribute [local instance] site_neg_invariant
variable {b : Box} {ℓ R : ℝ} {U V : Site → ℝ}

def oneCloud (ℓ : ℝ) := siteConv (greenKernel ℓ 1) (cloudPDF ℓ 1)
def rowCloud (ℓ : ℝ) (w : Bool) :=
  if w then siteConv (oneCloud ℓ) (cloudPDF ℓ 1) else oneCloud ℓ

theorem oneCloud_cont (hs : 1 < ℓ/2) : Continuous (oneCloud ℓ) :=
  siteConv_cont (greenKernel_int (by linarith) hs) (cloudPDF_cont zero_lt_one ℓ)

theorem rowCloud_cont (hs : 1 < ℓ/2) (w : Bool) : Continuous (rowCloud ℓ w) := by
  cases w
  · exact oneCloud_cont hs
  exact siteConv_cont (cont_int (oneCloud_cont hs)) (cloudPDF_cont zero_lt_one ℓ)

theorem rowCloud_bound (hs : 1 < ℓ/2) (w : Bool) (x : Site) :
    |rowCloud ℓ w x| ≤ pointAverageCost 1 := by
  cases w
  · exact green_average hs zero_lt_one hs x
  exact (smear_pdf (by linarith) zero_lt_one hs).abs_le (cont_int (oneCloud_cont hs))
    (green_average hs zero_lt_one hs) x

theorem siteConv_even (hu : ∀ x, U (-x) = U x) (hv : ∀ x, V (-x) = V x) (x : Site) :
    siteConv U V (-x) = siteConv U V x := by
  unfold siteConv
  rw [← integral_neg_eq_self (fun z ↦ U z * V (-x-z)) volume]
  have ha (z : Site) : -x - -z = -(x-z) := by abel
  simp only [hu,ha,hv]

theorem cloudPDF_even (ℓ R : ℝ) (x : Site) : cloudPDF ℓ R (-x) = cloudPDF ℓ R x := by
  simp [cloudPDF,smearKernel]

theorem rowCloud_even (hl : 0 < ℓ) (w : Bool) (x : Site) :
    rowCloud ℓ w (-x) = rowCloud ℓ w x := by
  have he : ∀ z, oneCloud ℓ (-z) = oneCloud ℓ z :=
    siteConv_even (greenKernel_even hl zero_lt_one) (cloudPDF_even _ _)
  cases w
  · exact he x
  exact siteConv_even he (cloudPDF_even _ _) x

theorem SitePDF.shift_here (hv : SitePDF V) (hu : Integrable U volume)
    {W : Site → ℝ} (hw : Integrable W volume) {c : ℝ} (x : Site)
    (he : ∀ y, V (x-y) ≠ 0 → U y ≤ W y + c) : siteConv U V x ≤ siteConv W V x + c := by
  conv_rhs => rhs; rw [← hv.const c x]
  unfold siteConv
  rw [← integral_add (hv.transfer x hw) (hv.transfer x (integrable_const _))]
  apply integral_mono (hv.transfer x hu) ((hv.transfer x hw).add
    (hv.transfer x (integrable_const _)))
  intro z
  simp only [Pi.add_apply,← add_mul]
  by_cases hz : V (x-z) = 0
  · simp [hz]
  exact mul_le_mul_of_nonneg_right (he z hz) (hv.nn _)

theorem rowCloud_raise (hs : 1 < b.side/2) (w : Bool) (x : Site) :
    siteConv (rowCloud b.side w) (cloudPDF b.side 1) x ≤
      rowCloud b.side w x + neutralMass 1 / b.volume := by
  have hv := smear_pdf b.side_pos zero_lt_one hs
  have he := (green_kernel zero_lt_one hs).average_gain zero_lt_one hs hv
  cases w
  · exact he x
  exact hv.shift_here (cont_int (rowCloud_cont hs true)) (cont_int (oneCloud_cont hs)) x
    (fun z _ ↦ he z)

theorem double_raise (hs : 1 < b.side/2) :
    ∀ᵐ x, rowCloud b.side true x ≤ greenKernel b.side 1 x - lossKernel b.side 1 x +
      2*neutralMass 1 / b.volume := by
  filter_upwards [(green_kernel zero_lt_one hs).point_gain zero_lt_one hs] with x hx
  have he := rowCloud_raise hs false x
  change rowCloud b.side true x ≤ oneCloud b.side x + _ at he
  change oneCloud b.side x = _ at hx
  rw [mul_div_assoc]
  linarith only [he,hx]

end CoulombBEC
