module

public import CoulombBEC.PointGraph

/-!
# Box-independent bound for the regular part of the neutral Green function
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real
variable {ℓ R : ℝ}

def regularGreenCost (R : ℝ) := shellConstant * (tailCost R 0 + tailCost R 1)

theorem regularGreenCost_pos (R : ℝ) : 0 < regularGreenCost R :=
  mul_pos shellConstant_pos (add_pos (tailCost_pos R 0) (tailCost_pos R 1))

theorem longSymbol_bound (hl : 0 < ℓ) (hr : 0 < R) :
    ∑' q, |longSymbol ℓ R q| ≤ ℓ^3 * regularGreenCost R := by
  apply Real.tsum_le_of_sum_le (fun _ ↦ abs_nonneg _)
  intro s
  have lo := coulomb_low hl zero_lt_one (s.filter fun q ↦ energy ℓ q < 1^2)
    (fun q hq ↦ (mem_filter.mp hq).2)
  have hi := green_sq_high hl zero_lt_one (s.filter fun q ↦ 1^2 ≤ energy ℓ q)
    (fun q hq ↦ (mem_filter.mp hq).2)
  have hb := add_le_add (mul_le_mul_of_nonneg_right lo (tailCost_pos R 0).le)
    (mul_le_mul_of_nonneg_right hi (tailCost_pos R 1).le)
  refine le_trans ?_ (hb.trans_eq (by unfold regularGreenCost; ring))
  rw [sum_filter,sum_filter,sum_mul,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun q _ ↦ ?_
  rw [longSymbol,abs_mul,abs_of_nonneg (green_nonneg _ _)]
  by_cases hq : energy ℓ q < 1^2
  · rw [ite_eq_left hq,ite_eq_right (not_le.mpr hq),zero_mul,add_zero]
    exact mul_le_mul_of_nonneg_left (smoothFactor_le hr _ _) (green_nonneg _ _)
  · rw [ite_eq_right hq,ite_eq_left (le_of_not_gt hq),zero_mul,zero_add]
    have hp : 0 < energy ℓ q := by linarith only [not_lt.mp hq]
    have hh : energy ℓ q * |smoothFactor ℓ R q| ≤ tailCost R 1 := by
      simpa [energy,radius,smoothFactor] using coreTail_bound hr 1 (point (mesh ℓ) q)
    unfold green
    field_simp
    exact hh

theorem longKernel_bound (hl : 0 < ℓ) (hr : 0 < R) (z : Site) :
    |longKernel ℓ R z| ≤ regularGreenCost R := by
  refine (Complex.abs_re_le_norm _).trans ?_
  have hg : Summable (fun q ↦ ‖((longSymbol ℓ R q / ℓ^3:ℝ):ℂ) * waveFn q z‖) := by
    simpa only [norm_mul,wave_norm,Complex.norm_real,mul_one] using
      ((longSymbol_sum hl hr).div_const (ℓ^3)).norm
  refine (norm_tsum_le_tsum_norm hg).trans ?_
  simp only [norm_mul,wave_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_div,abs_of_pos (pow_pos hl 3),tsum_div_const]
  rw [div_le_iff₀ (by positivity)]
  exact (longSymbol_bound hl hr).trans_eq (mul_comm ..)

theorem greenKernel_even (hl : 0 < ℓ) (hr : 0 < R) (z : Site) :
    greenKernel ℓ R (-z) = greenKernel ℓ R z := by
  have he : longKernel ℓ R (-z) = longKernel ℓ R z := by
    have hs := (longSymbol_sum hl hr).div_const (ℓ^3)
    have hh := (siteSeries_sum hs z).map (starRingEnd ℂ) Complex.continuous_conj
    have ht : siteSeries (fun p ↦ longSymbol ℓ R p / ℓ^3) (-z) =
        conj (siteSeries (fun p ↦ longSymbol ℓ R p / ℓ^3) z) :=
      (siteSeries_sum hs (-z)).unique (hh.congr_fun fun p ↦ by simp [wave_inv])
    rw [longKernel,longKernel,ht,Complex.conj_re]
  simp only [greenKernel,centeredCore,siteCore,he,siteRadius_neg]

end CoulombBEC
