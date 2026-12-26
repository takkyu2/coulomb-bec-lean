module

public import CoulombBEC.LocalBump
public import CoulombBEC.NetworkFloor
public import CoulombBEC.AverageLoss
public import CoulombBEC.GreenAverage

/-!
# Unit-scale orbitals with a fixed kinetic budget
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ s R : ℝ} {i j : Fin N} {z : Site} {X : Torus N}

def testOrb (ℓ : ℝ) (z x : Site) : ℂ :=
  ((Real.sqrt (ℓ^3 * cloudHeight 1) * ballBump ℓ 1 (x-z) : ℝ) : ℂ)
def trialBudget := cloudHeight 1 * (2*bumpExpense 1) / cloudHeight 2

theorem trialBudget_nn : 0 ≤ trialBudget :=
  div_nonneg (mul_nonneg (cloudHeight_pos zero_lt_one).le
    (mul_nonneg (by norm_num) (bumpExpense_nn 1))) (cloudHeight_pos (by norm_num)).le

theorem testOrb_cont (ℓ : ℝ) (z : Site) : Continuous (testOrb ℓ z) :=
  Complex.continuous_ofReal.comp (continuous_const.mul
    ((ballBump_cont zero_lt_one ℓ).comp (continuous_id.sub continuous_const)))

theorem testOrb_sq (hl : 0 < ℓ) (z x : Site) :
    ‖testOrb ℓ z x‖^2 = cloudPDF ℓ 1 (x-z) := by
  rw [testOrb,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,
    Real.sq_sqrt (mul_nonneg (pow_pos hl _).le (cloudHeight_pos zero_lt_one).le),mul_assoc]
  rfl

theorem testOrb_smooth (hl : 0 < ℓ) (hs : 1 < ℓ/2) (z : Site) (i : Fin N) :
    BoxSmooth ℓ (atLabel i (testOrb ℓ z)) :=
  ((sampleBump_smooth hl zero_lt_one hs i z).scale
    (Real.sqrt (ℓ^3 * cloudHeight 1))).cplx

theorem testOrb_kin (hl : 0 < ℓ) (hs : 1 < ℓ/2) (z : Site) (i : Fin N) (X : Torus N) :
    dirDensity ℓ (atLabel i (testOrb ℓ z)) X ≤ trialBudget * cloudPDF ℓ 2 (site X i-z) := by
  let c := Real.sqrt (ℓ^3 * cloudHeight 1)
  have h := sampleBump_smooth hl zero_lt_one hs i z
  have hc := cloudHeight_pos zero_lt_one
  have h2 : 0 < cloudHeight 2 := cloudHeight_pos (by norm_num)
  have he : dirDensity ℓ (atLabel i (testOrb ℓ z)) X =
      c^2 * realDir ℓ (sampleBump ℓ 1 i z) X := by
    change (∑ a, ‖axisD ℓ a (complexifyField (c • sampleBump ℓ 1 i z)) X‖^2) = _
    simp only [(h.scale c).d_cplx hl,h.d_scale hl,complexifyField,Pi.smul_apply,
      smul_eq_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,realDir,mul_sum]
  rw [he]
  refine (mul_le_mul_of_nonneg_left (sampleBump_cost hl zero_lt_one hs i z X)
    (sq_nonneg c)).trans ?_
  unfold reached cloudPDF
  split
  next hx =>
    unfold smearKernel
    rw [smearRad_near (by norm_num) (radius_nn hl _) (by linarith only [hx])]
    unfold c trialBudget
    rw [Real.sq_sqrt (by positivity)]
    field_simp
    exact le_of_eq (by ring)
  · rw [mul_zero,mul_zero]
    exact mul_nonneg trialBudget_nn (mul_nonneg (pow_pos hl _).le
      (smear_bounds (by norm_num) _ _).1)

theorem testOrb_trial (hs : 2 < ℓ/2) (z : Site) :
    SiteTrial ℓ trialBudget (testOrb ℓ z) where
  cont := testOrb_cont ℓ z
  mass := by
    have hl : 0 < ℓ := by linarith
    simp only [testOrb_sq hl,integral_sub_right_eq_self]
    exact cloudPDF_total hl zero_lt_one (by linarith)
  smooth := testOrb_smooth (by linarith) (by linarith) z
  cost := by
    intro n i X
    have hl : 0 < ℓ := by linarith
    have hs' : 1 < ℓ/2 := by linarith
    have h := (testOrb_smooth hl hs' z i).dir_cont hl
    have hd := (cloudPDF_cont (by norm_num : (0:ℝ)<2) ℓ).comp
      (continuous_id.sub (continuous_const (y:=z)))
    unfold replaceAvg
    calc
      _ ≤ ∫ x, trialBudget * cloudPDF ℓ 2 (x-z) := by
        apply integral_mono (cont_int (h.comp ((continuous_replace i).comp
          (continuous_const.prodMk continuous_id)))) (cont_int (continuous_const.mul hd))
        intro x
        have h0 := testOrb_kin hl hs' z i (replace X i x)
        rw [site_replace] at h0
        exact h0
      _ = trialBudget := by rw [integral_const_mul,integral_sub_right_eq_self,
        cloudPDF_total hl (by norm_num) hs,mul_one]

end CoulombBEC
