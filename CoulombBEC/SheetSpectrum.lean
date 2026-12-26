module

public import CoulombBEC.SheetAverage
public import CoulombBEC.CloudMoments
public import CoulombBEC.ChargeRedistribution

/-!
# Uniform Fourier control of averages on a finite translating array
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open scoped BigOperators

namespace Fluct

variable {b : Box} {F : FieldFn b.N} {ψ : Amp b.N} {N : ℕ}
    {U : Site → ℂ} {u : Site → ℝ}

variable {I : Type} [Fintype I] [Nonempty I] {n : ℕ} [NeZero n] {ℓ R : ℝ}

theorem sheet_coeff (hu : Continuous u) (a : I → Cell n) (p : Wave) :
    ‖siteCoeff (fun z ↦ (sheet u a z:ℂ)) p‖ ≤ ‖siteCoeff (fun z ↦ (u z:ℂ)) p‖ := by
  let f (i : I) (z : Site) := waveFn (-p) z * (moved u (meshSite (a i)) z:ℂ)
  have hi (i : I) : Integrable (f i) :=
    ((waveFn (-p)).continuous.mul (Complex.continuous_ofReal.comp
      (moved_cont hu _))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (i : I) : ‖∫ z, f i z‖ = ‖siteCoeff (fun z ↦ (u z:ℂ)) p‖ := by
    simp only [f,moved,sub_eq_add_neg]
    change ‖siteCoeff (fun z ↦ (u (z+ -meshSite (a i)):ℂ)) p‖ = _
    rw [coeff_shift (fun z ↦ (u z:ℂ)) _ p,norm_mul,wave_norm,one_mul]
  conv_lhs =>
    simp only [siteCoeff,sheet,expect_eq_sum_div_card,Complex.ofReal_div,Complex.ofReal_sum,
      Complex.ofReal_natCast,← mul_div_assoc,mul_sum]
  change ‖∫ z,(∑ i,f i z) / ((univ : Finset I).card:ℂ)‖ ≤ _
  rw [integral_div,integral_finsetSum _ (fun i _ ↦ hi i),norm_div,Complex.norm_natCast]
  refine (div_le_div_of_nonneg_right (norm_sum_le ..) (Nat.cast_nonneg _)).trans ?_
  simp only [he,← expect_eq_sum_div_card,Finset.expect_const univ_nonempty,le_refl]

theorem sheet_band (hl : 0 < ℓ) (hr : 1 ≤ R) (hs : R < ℓ/2) (a : I → Cell n) :
    Band ℓ (fun z ↦ (sheet (cloudPDF ℓ R) a z:ℂ)) ((cloudEnvelope 1)^2) := by
  intro p
  have hR : 0 < R := by linarith
  have he := sheet_coeff (cloudPDF_cont hR ℓ) a p
  rw [cloudPDF_coeff hl hR hs,Complex.norm_real,Real.norm_eq_abs] at he
  have hb := cloud_decay (ℓ:=ℓ) hR 1 p
  rw [pow_one] at hb
  rw [energy,← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (radius_nonneg _ _) (norm_nonneg _))
    ((mul_le_mul (le_mul_of_one_le_left (radius_nonneg _ _) hr) he (norm_nonneg _)
      (mul_nonneg hR.le (radius_nonneg _ _))).trans hb) _

end Fluct

end CoulombBEC
