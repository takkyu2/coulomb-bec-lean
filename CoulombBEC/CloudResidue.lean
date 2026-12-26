module

public import CoulombBEC.ContinuousField

/-!
# The two subtracted clouds leave an explicit short-range square-integrable kernel
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real
variable {b : Box} {ℓ : ℝ} {x : Site}

def shortCharge (ℓ : ℝ) (x : Site) :=
  lossKernel ℓ 1 x + siteConv (lossKernel ℓ probeRadius) (cloudPDF ℓ 1) x

def fullOffset (b : Box) := (neutralMass 1 + neutralMass probeRadius) / b.volume

def singularCost :=
  2 * (profileSup smearProfile / (4*π))^2 * (4*π) +
  2 * (dropHeight probeRadius)^2 * (volumeShell * 2^3)

theorem singularCost_nn : 0 ≤ singularCost := by
  have := volumeShell_pos
  unfold singularCost
  positivity

theorem shortCharge_far (hl : 0 < ℓ) (hx : 2 ≤ siteRadius ℓ x) : shortCharge ℓ x = 0 := by
  rw [shortCharge,lossKernel,lossFar zero_lt_one (by linarith),
    loss_average_zero hl probeRadius_pos (by linarith only [hx,probeRadius_small]),zero_add]

theorem shortCharge_lp (hl : 1 < ℓ/2) : MemLp (shortCharge ℓ) 2 volume := by
  have hr := probeRadius_pos
  have hℓ : 0 < ℓ := by linarith
  have hi := (loss_lp hℓ hr (probeRadius_small.trans hl)).integrable (by norm_num)
  exact (loss_lp hℓ zero_lt_one hl).add ((siteConv_cont hi
    (cloudPDF_cont zero_lt_one _)).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

theorem shortCharge_int (hl : 1 < ℓ/2) : Integrable (fun x ↦ shortCharge ℓ x^2) volume := by
  have h := shortCharge_lp hl
  simpa only [Real.norm_eq_abs,sq_abs] using (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h

theorem shortCharge_point (hl : 1 < ℓ/2) (x : Site) :
    shortCharge ℓ x^2 ≤
      2 * (profileSup smearProfile / (4*π))^2 * ballKernel ℓ 1 0 x +
      2 * (dropHeight probeRadius)^2 * reached ℓ 2 x := by
  have hℓ : 0 < ℓ := by linarith
  have hy := radius_nn hℓ x
  have ht := pow_le_pow_left₀ (loss_nn zero_lt_one hy) (loss_finite zero_lt_one hy) 2
  change lossKernel ℓ 1 x ^2 ≤ (_ * ballKernel ℓ 1 1 x)^2 at ht
  rw [mul_pow,ballKernel_sq] at ht
  have hn : 0 ≤ siteConv (lossKernel ℓ probeRadius) (cloudPDF ℓ 1) x :=
    integral_nonneg fun y ↦ mul_nonneg (loss_nn probeRadius_pos (radius_nn hℓ y))
      ((smear_pdf hℓ zero_lt_one hl).nn _)
  have hb : siteConv (lossKernel ℓ probeRadius) (cloudPDF ℓ 1) x ^ 2 ≤
      dropHeight probeRadius ^2 * reached ℓ 2 x := by
    unfold reached
    split
    · rw [mul_one]
      exact pow_le_pow_left₀ hn (loss_average hℓ probeRadius_pos
        (probeRadius_small.trans hl) x) _
    next hh =>
      rw [loss_average_zero hℓ probeRadius_pos (by linarith only [hh,probeRadius_small])]
      norm_num
  unfold shortCharge
  nlinarith only [ht,hb,sq_nonneg (lossKernel ℓ 1 x -
    siteConv (lossKernel ℓ probeRadius) (cloudPDF ℓ 1) x)]

theorem shortCharge_norm (hl : 1 < ℓ/2) :
    ℓ^3 * (∫ x, shortCharge ℓ x^2) ≤ singularCost := by
  have hℓ : 0 < ℓ := by linarith
  let c := 2 * (profileSup smearProfile / (4*π))^2
  let e := 2 * (dropHeight probeRadius)^2
  have hi := (ballKernel_int hℓ zero_lt_one hl 0).const_mul c
  have hj := (reached_int ℓ 2).const_mul e
  have hh := integral_mono (shortCharge_int hl) (hi.add hj) (shortCharge_point hl)
  rw [integral_add' hi hj,integral_const_mul,integral_const_mul,ballKernel_integral hℓ
    zero_lt_one hl,ballMass] at hh
  refine (mul_le_mul_of_nonneg_left hh (pow_pos hℓ 3).le).trans ?_
  rw [mul_add]
  refine add_le_add (le_of_eq ?_) ?_
  · unfold c
    norm_num
    field_simp
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (reached_volume hℓ zero_lt_two) (by unfold e; positivity)

theorem point_decomposition (hl : 1 < b.side/2) :
    ∀ᵐ x, greenKernel b.side 1 x =
      fineSignal b.side x + shortCharge b.side x - fullOffset b := by
  have hg := green_kernel (b:=b) zero_lt_one hl
  filter_upwards [hg.point_gain zero_lt_one hl] with x hx
  have ht := hg.test_loss probeRadius_pos (probeRadius_small.trans hl)
    (smear_pdf b.side_pos zero_lt_one hl) x
  rw [fullOffset,add_div,shortCharge,fineSignal,oneCloud]
  linarith only [ht,hx]

end CoulombBEC
