module

public import CoulombBEC.ThirdShell
public import CoulombBEC.Shield
public import CoulombBEC.PathGeometry

/-!
# Translation of the compact annulus costs one more inverse power of distance
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ σ R ε : ℝ} {i j k l : Fin N} {X : Torus N} {p : Wave}

theorem shield_dom (hl : 0 < ℓ) (hr : 0 < R) {z : Site} {s : ℝ}
    (hs : R/2 ≤ s) (hz : siteRadius ℓ z ≤ s + R) : (s^4)⁻¹ ≤ 16 * shield ℓ R z := by
  by_cases hh : siteRadius ℓ z ≤ 2*R
  · have hb : (R^4)⁻¹ ≤ shield ℓ R z := by
      simpa only [shield,ite_eq_left hh,mul_one] using
        (le_add_of_nonneg_right (a:=(R^4)⁻¹) (fourthTail_nn ℓ (2*R) z))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by norm_num))
    refine (inv_anti₀ (by positivity : 0 < (R/2)^4)
      (pow_le_pow_left₀ (by positivity) hs 4)).trans_eq ?_
    ring
  have ht := lt_of_not_ge hh
  have hp : 0 < siteRadius ℓ z := by linarith
  have hb := (fourthTail_dom hl (by positivity : 0 < 2*R) ht).trans (shield_tail _ _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by norm_num))
  refine (inv_anti₀ (by positivity : 0 < (siteRadius ℓ z/2)^4)
    (pow_le_pow_left₀ (by positivity) (show siteRadius ℓ z/2 ≤ s by linarith) 4)).trans_eq ?_
  ring

theorem CutBand.band_shift (h : CutBand ℓ (ℓ/8) R) (hn : i ≠ j)
    {y : Space} (hy : ‖y‖ ≤ R) (X : Torus N) (c a : Three) :
    ‖bandHessian ℓ (ℓ/8) R i j c a (labelStep ℓ X j y 1) -
      bandHessian ℓ (ℓ/8) R i j c a X‖ ≤
      3 * (‖y‖ * (bandBudget 3 * (16 * shield ℓ R (relativeSite i j X)))) := by
  refine (((h.smooth i j).cplx.p (i,c)).p (i,a)).step_bound h.side X j y ?_
  intro t ht u
  let Y := labelStep ℓ X j y t
  change ‖pD ℓ (j,u) (bandHessian ℓ (ℓ/8) R i j c a) Y‖ ≤ _
  by_cases hh : sep ℓ i j Y < R/2
  · rw [h.third_off hh,norm_zero]
    exact mul_nonneg (bandBudget_nn _) (mul_nonneg (by norm_num) (shield_nn _ _ _))
  have ha := sep_labelStep h.side X hn (hy.trans_lt (by linarith [h.side,h.ordered])) ht
  refine (h.third_estimate (show 0 < sep ℓ i j Y by linarith [h.small]) c a (j,u)).trans ?_
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (shield_dom h.side h.small (le_of_not_gt hh)
    (ha.trans (add_le_add le_rfl hy))) (bandBudget_nn _)

end CoulombBEC
