module

public import CoulombBEC.UnitHessian
public import CoulombBEC.HeatCharacter

/-!
# The periodic image term gains an inverse fourth power of the box length
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ R : ℝ} {i j : Fin N} {u : Wave → ℝ}

def unitSymbol (c a : Three) :=
  diffSymbol 1 a (diffSymbol 1 c (farSymbol 1 (1/8)))

def imageBudget := ∑ c : Three, ∑ a : Three, ∑' q : Wave,
  (1+energy 1 q) * |unitSymbol c a q|

theorem imageBudget_nn : 0 ≤ imageBudget := by
  unfold imageBudget
  exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ tsum_nonneg fun q ↦
    mul_nonneg (add_nonneg zero_le_one (energy_nonneg _ _)) (abs_nonneg _)

theorem image_sum (c a : Three) :
    (∑' q : Wave, (1+energy 1 q) * |unitSymbol c a q|) ≤ imageBudget := by
  have hh (j i) : 0 ≤ ∑' q : Wave, (1+energy 1 q)*|unitSymbol j i q| :=
    tsum_nonneg fun _ ↦ mul_nonneg (add_nonneg zero_le_one (energy_nonneg _ _)) (abs_nonneg _)
  exact (single_le_sum (fun i _ ↦ hh c i) (mem_univ a)).trans
    (single_le_sum (fun j _ ↦ sum_nonneg fun i _ ↦ hh j i) (mem_univ c))

theorem wave_chord_unit (hl : 0 < ℓ) (z : Site) (y : Space) (q : Wave) :
    ‖waveFn q (z-shiftBy ℓ y) - waveFn q z‖ ≤ ‖y‖ / ℓ * (1+energy 1 q) := by
  have he : ‖waveFn q (shiftBy ℓ y)-1‖ ≤ ‖y‖ * radius ℓ q := by
    apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (radius_nonneg _ _))
    rw [mul_pow]
    exact shiftBy_chord ℓ y q
  rw [wave_difference,show ∀ a b : ℂ, a * conj b - a = a * conj (b-1) from
    fun a b ↦ by rw [map_sub,map_one]; ring,norm_mul,wave_norm,one_mul,Complex.norm_conj]
  rw [radius_unit hl,← mul_div_assoc,← div_mul_eq_mul_div] at he
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold energy
  nlinarith [sq_nonneg (radius 1 q-1)]

theorem image_shift (hl : 0 < ℓ) (z : Site) (y : Space) (c a : Three) :
    ‖farHessian ℓ (ℓ/8) c a (z-shiftBy ℓ y) - farHessian ℓ (ℓ/8) c a z‖ ≤
      imageBudget * ‖y‖ / ℓ^4 := by
  have hr : Rapid 1 (unitSymbol c a) :=
    ((far_rapid one_pos (by norm_num : (0:ℝ)<1/8)).diff c).diff a
  have hs : Summable (fun q ↦ (1+energy 1 q) * |unitSymbol c a q|) := by
    simpa only [pow_one,abs_mul,abs_of_nonneg (energy_nonneg _ _),add_mul,one_mul] using
      hr.sum.abs.add (hr 1).abs
  have hd := (siteSeries_sum hr.sum (z-shiftBy ℓ y)).sub (siteSeries_sum hr.sum z)
  have hb := hs.mul_left (‖y‖ / ℓ)
  have hi := hd.summable.norm
  have he := (norm_tsum_le_tsum_norm hi).trans (hi.tsum_le_tsum (fun q ↦ by
    rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (wave_chord_unit hl z y q) (abs_nonneg _)).trans_eq
      (by ring)) hb)
  rw [hd.tsum_eq,tsum_mul_left] at he
  rw [farHessian_unit hl,farHessian_unit hl,← mul_sub,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 1/ℓ^3)]
  refine (mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left
    (image_sum c a) (by positivity))) (by positivity : 0 ≤ 1/ℓ^3)).trans_eq ?_
  ring

end CoulombBEC
