module

public import CoulombBEC.CloudBand

/-!
# Positive normalized convolutions preserve every frequency envelope
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {ℓ R A : ℝ} {n : ℕ} {U V : Site → ℝ}

theorem SitePDF.coeff (h : SitePDF V) (p : Wave) :
    ‖siteCoeff (fun x ↦ (V x:ℂ)) p‖ ≤ 1 := by
  unfold siteCoeff
  refine norm_integral_le_integral_norm (μ:=volume) _ |>.trans ?_
  simp only [norm_mul,wave_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h.nn _)]
  exact h.mass.le

theorem CloudBand.conv (h : CloudBand ℓ R n A U) (hl : 0 < ℓ) (hr : 0 < R)
    (hv : SitePDF V) : CloudBand ℓ R n A (siteConv U V) := by
  obtain ⟨ha,u,hu,hb⟩ := h
  refine ⟨ha,fun p ↦ u p * siteCoeff (fun y ↦ (V y:ℂ)) p,fun x ↦ ?_,fun p ↦ ?_⟩
  · let G := fun p y ↦ (V y:ℂ) * (u p * waveFn p (x-y))
    have hi (p) : Integrable (G p) volume :=
      cont_int ((Complex.continuous_ofReal.comp hv.cont).mul
        (continuous_const.mul ((waveFn p).continuous.comp (continuous_const.sub continuous_id))))
    have ht : Summable (fun p ↦ ∫ y, ‖G p y‖) := by
      have hs := ((cloud_moment_sum hl hr n).mul_left A).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) hb
      simpa only [G,norm_mul,wave_norm,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (hv.nn _),mul_one,integral_mul_const,hv.mass,one_mul] using hs
    have hc (p) : (∫ y, G p y) =
        u p * siteCoeff (fun y ↦ (V y:ℂ)) p * waveFn p x := by
      rw [siteCoeff,← integral_const_mul,← integral_mul_const]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by
        simp only [G,wave_difference,wave_neg]; ring)
    have hs (y) : (∑' p, G p y) = ((V y * U (x-y):ℝ):ℂ) :=
      ((hu (x-y)).mul_left (V y:ℂ)).tsum_eq.trans (Complex.ofReal_mul ..).symm
    rw [siteConv_swap,siteConv,← integral_complex_ofReal]
    simp_rw [← hs]
    have hh := hasSum_integral_of_summable_integral_norm hi ht
    exact hh.congr_fun fun p ↦ (hc p).symm
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hv.coeff p)).trans (hb p)

end CoulombBEC
