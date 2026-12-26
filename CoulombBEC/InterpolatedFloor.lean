module

public import CoulombBEC.CensusBudget
public import CoulombBEC.SurveyDerivative

/-!
# Absorbing a cost in a lower bound by interpolation
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {Q : Type} [Fintype Q] {ℓ E r A d : ℝ} {W Y Z : Torus N → ℝ}

theorem TestFloor.interpolate (h : TestFloor ℓ E W) (g : TestFloor ℓ E Y)
    (hl : 0 < ℓ) (hd : 1 ≤ d) (hz : Integrable Z volume)
    (he : ∀ X, (d-1)*W X + Y X ≤ d * (Z X + r)) : TestFloor ℓ (E-r) Z := by
  refine ⟨hz,fun B hb ↦ ?_⟩
  have hc : Continuous (fun X ↦ ‖B X‖^2) := (hb.cont hl).norm.pow 2
  have iw := int_times_cont h.1 hc
  have iy := int_times_cont g.1 hc
  have iz := int_times_cont hz hc
  have ir := (cont_int (μ:=volume) hc).const_mul r
  have hi := integral_mono (((iw.const_mul (d-1)).add iy)) ((iz.add ir).const_mul d)
    (fun X ↦ show (d-1)*(W X*‖B X‖^2) + Y X*‖B X‖^2 ≤
        d * (Z X*‖B X‖^2 + r*‖B X‖^2) by
      simpa only [add_mul,mul_assoc] using mul_le_mul_of_nonneg_right (he X) (sq_nonneg ‖B X‖))
  rw [integral_add' (iw.const_mul _) iy,integral_const_mul,integral_const_mul,
    integral_add' iz ir,integral_const_mul] at hi
  change (d-1)*expect B W + expect B Y ≤ d*(expect B Z + r*normSq B) at hi
  apply (mul_le_mul_iff_right₀ (zero_lt_one.trans_le hd)).mp
  linarith only [mul_le_mul_of_nonneg_left (h.2 B hb) (sub_nonneg.mpr hd),g.2 B hb,hi]

def linearProbe (c : Q → ℝ) (u : Q → Torus N → ℝ) := ∑ q, c q • u q

variable {u : Q → Torus N → ℝ} {c : Q → ℝ}

theorem linearProbe_smooth (hu : ∀ q, BoxSmooth ℓ (u q)) (c : Q → ℝ) :
    BoxSmooth ℓ (linearProbe c u) := BoxSmooth.sum fun q _ ↦ (hu q).scale (c q)

theorem linearProbe_dir (hu : ∀ q, BoxSmooth ℓ (u q)) (hl : 0 < ℓ)
    (hc : ∀ q, |c q| ≤ A) (X : Torus N) :
    realDir ℓ (linearProbe c u) X ≤ A^2 * jointDir ℓ u X := by
  rw [realDir,jointDir,mul_sum]
  refine sum_le_sum fun a _ ↦ ?_
  rw [← mul_pow,← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  rw [linearProbe,BoxSmooth.d_sum (fun q _ ↦ (hu q).scale (c q)) hl,mul_sum]
  simp only [Finset.sum_apply]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun q _ ↦ ?_)
  rw [(hu q).d_scale hl,Pi.smul_apply,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (hc q) (abs_nonneg _)

end CoulombBEC
