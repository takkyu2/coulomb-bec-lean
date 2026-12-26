module

public import CoulombBEC.SmoothGreenBound
public import CoulombBEC.ProbabilityKernel

/-!
# Independent upper bounds on the single and double averages of the physical kernel
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

attribute [local instance] site_neg_invariant
variable {U V : Site → ℝ} {ℓ R : ℝ} {b : Box}
open Real

theorem coreMean (hl : 0 < ℓ) (hs : 1 < ℓ/2) :
    (∫ z, siteCore ℓ 1 z) ≤ 1 / ℓ^3 := by
  have hi := integral_mono (siteCore_int hl zero_lt_one hs)
    ((ballKernel_int hl zero_lt_one hs 1).div_const (4*π)) (siteCore_le hl zero_lt_one)
  rw [integral_div,ballKernel_integral hl zero_lt_one hs,ballMass] at hi
  refine hi.trans ?_
  norm_num
  field_simp
  norm_num

def pointAverageCost (R : ℝ) := 1 + regularGreenCost 1 + cloudHeight R

theorem greenKernel_bound (hs : 1 < ℓ/2) (z : Site) :
    |greenKernel ℓ 1 z| ≤ siteCore ℓ 1 z + (1 + regularGreenCost 1) := by
  have hl : 1 ≤ ℓ := by linarith
  have hp := zero_lt_one.trans_le hl
  have hc := siteCore_nn hp 1
  have he := (abs_add_le (centeredCore ℓ 1 z) (longKernel ℓ 1 z)).trans
    (add_le_add (abs_sub _ _) (longKernel_bound hp zero_lt_one z))
  change |siteCore ℓ 1 z - (∫ t, siteCore ℓ 1 t) + longKernel ℓ 1 z| ≤ _
  unfold centeredCore at he
  rw [abs_of_nonneg (hc z),abs_of_nonneg (integral_nonneg hc)] at he
  have hb : 1 / ℓ^3 ≤ 1 := (div_le_self (by norm_num) (one_le_pow₀ hl))
  linarith only [he,coreMean hp hs,hb]

theorem greenKernel_int (hl : 0 < ℓ) (hs : 1 < ℓ/2) : Integrable (greenKernel ℓ 1) volume :=
  (centeredCore_integrable hl zero_lt_one hs).add
    (cont_int (Complex.continuous_re.comp
      (siteSeries_cont ((longSymbol_sum hl zero_lt_one).div_const _))))

theorem green_average (hs : 1 < ℓ/2) (hr : 0 < R) (hR : R < ℓ/2) (x : Site) :
    |siteConv (greenKernel ℓ 1) (cloudPDF ℓ R) x| ≤ pointAverageCost R := by
  have hl := hr.trans hR
  have hp : 0 < ℓ := by linarith
  have hv := smear_pdf hp hr hR
  have hg := greenKernel_int hp hs
  have ht := siteCore_int hp zero_lt_one hs
  let c := 1 + regularGreenCost 1
  let d := ℓ^3 * cloudHeight R
  have hd : 0 ≤ d := mul_nonneg (by positivity) (cloudHeight_pos hr).le
  have he (z) : |greenKernel ℓ 1 z * cloudPDF ℓ R (x-z)| ≤
      siteCore ℓ 1 z * d + c * cloudPDF ℓ R (x-z) := by
    rw [abs_mul,abs_of_nonneg (hv.nn _)]
    refine (mul_le_mul_of_nonneg_right (greenKernel_bound hs z) (hv.nn _)).trans ?_
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (smear_bounds hr _ _).2 (pow_pos hp 3).le)
      (siteCore_nn hp 1 z)) le_rfl
  unfold siteConv
  refine abs_integral_le_integral_abs.trans ((integral_mono (hv.transfer x hg).abs
    ((ht.mul_const d).add (hv.transfer x (integrable_const c))) he).trans ?_)
  simp only [Pi.add_apply]
  rw [integral_add (ht.mul_const d) (hv.transfer x (integrable_const c)),integral_mul_const]
  change _ + siteConv (fun _ ↦ c) (cloudPDF ℓ R) x ≤ _
  rw [hv.const]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_right (coreMean hp hs) hd) le_rfl)
  rw [show 1/ℓ^3*d = cloudHeight R by unfold d; field_simp]
  exact (add_comm ..).le

end CoulombBEC
