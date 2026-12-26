module

public import CoulombBEC.SiteKernel
public import CoulombBEC.SmoothEnvelope

/-!
# Fourier synthesis of the smooth complement of a local Coulomb kernel
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {ℓ R : ℝ} {u : Wave → ℝ}

def siteSeries (u : Wave → ℝ) (z : Site) := ∑' q, (u q:ℂ) * waveFn q z

theorem siteSeries_cont (h : Summable u) : Continuous (siteSeries u) :=
  continuous_tsum (fun q ↦ continuous_const.mul (waveFn q).continuous) h.norm
    (fun q z ↦ by rw [norm_mul,wave_norm,Complex.norm_real,mul_one])

theorem siteSeries_sum (h : Summable u) (z : Site) :
    HasSum (fun q ↦ (u q:ℂ) * waveFn q z) (siteSeries u z) := by
  have hh : Summable (fun q ↦ ‖(u q:ℂ) * waveFn q z‖) := by
    simpa only [norm_mul,wave_norm,Complex.norm_real,mul_one] using h.norm
  exact hh.of_norm.hasSum

theorem siteSeries_real (h : Summable u) (he : ∀ q, u (-q) = u q) (z : Site) :
    ((siteSeries u z).re:ℂ) = siteSeries u z := by
  apply Complex.conj_eq_iff_re.mp
  have ha := ((Equiv.neg Wave).hasSum_iff.mpr (siteSeries_sum h z))
  have hb := (siteSeries_sum h z).map (starRingEnd ℂ) Complex.continuous_conj
  exact hb.unique (ha.congr_fun fun q ↦ by simp [he,wave_neg])

theorem siteSeries_coeff (h : Summable u) (p : Wave) :
    siteCoeff (siteSeries u) p = (u p : ℂ) := by
  let f (q : Wave) (z : Site) := (u q:ℂ) * waveFn (q-p) z
  have he (z : Site) : waveFn (-p) z * siteSeries u z = ∑' q, f q z := by
    rw [siteSeries,← tsum_mul_left]
    exact tsum_congr fun q ↦ by simp only [f,sub_eq_add_neg,wave_add];ring
  have hi (q) : Integrable (f q) volume :=
    (continuous_const.mul (waveFn (q-p)).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hs : Summable (fun q ↦ ∫ z, ‖f q z‖) := by
    simp only [f,norm_mul,wave_norm,Complex.norm_real,mul_one,integral_const,
      probReal_univ,one_smul]
    exact h.norm
  unfold siteCoeff
  simp_rw [he]
  rw [← integral_tsum_of_summable_integral_norm hi hs]
  simp [f,integral_const_mul,wave_integral,sub_eq_zero]

def longSymbol (ℓ R : ℝ) (q : Wave) := green ℓ q * smoothFactor ℓ R q

@[simp] theorem longSymbol_neg (ℓ R : ℝ) (q : Wave) :
    longSymbol ℓ R (-q) = longSymbol ℓ R q := by simp [longSymbol]

theorem longSymbol_weighted (hl : 0 < ℓ) (hr : 0 < R) (m : ℕ) :
    Summable (fun q ↦ energy ℓ q ^ m * longSymbol ℓ R q) := by
  refine Summable.of_abs (((green_square hl).1.mul_left (tailCost R (m+1))).of_nonneg_of_le
    (fun _ ↦ abs_nonneg _) fun q ↦ ?_)
  by_cases hq : q = 0
  · simp [hq,longSymbol]
  have hp := energy_pos hl hq
  have hh : energy ℓ q ^ (m+1) * |smoothFactor ℓ R q| ≤ tailCost R (m+1) := by
    simpa only [energy,radius,← pow_mul,smoothFactor] using
      coreTail_bound hr (m+1) (point (mesh ℓ) q)
  rw [longSymbol,abs_mul,abs_mul,abs_of_pos (pow_pos hp _),
    abs_of_nonneg (green_nonneg _ _),green]
  field_simp
  rw [pow_succ] at hh
  exact hh

theorem longSymbol_sum (hl : 0 < ℓ) (hr : 0 < R) : Summable (longSymbol ℓ R) := by
  simpa only [pow_zero,one_mul] using longSymbol_weighted hl hr 0

end CoulombBEC
