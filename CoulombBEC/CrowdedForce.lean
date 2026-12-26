module

public import CoulombBEC.FourthTail
public import CoulombBEC.IsolationWeights

/-!
# Failure of isolation costs an integrable extra particle at the singular endpoint
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ σ : ℝ} {i j k : Fin N} {X : Torus N}
variable {δ r : ℝ}

theorem repel_zero_le (hl : 0 < ℓ) (i k : Fin N) (X : Torus N) :
    repel ℓ 0 i k X ≤ 256 * (sep ℓ i k X^4)⁻¹ := by
  have hf := flat_compare hl i k X
  have he : safeSq ℓ 0 i k X = flatSq ℓ i k X := by simp [safeSq]
  rw [repel,he,inv_pow]
  rcases (sep_nn hl i k X).eq_or_lt with h|h
  · rw [← h] at hf ⊢
    rw [show flatSq ℓ i k X = 0 by norm_num at hf; linarith]
    norm_num
  have ht : 0 < flatSq ℓ i k X := (by positivity : 0 < sep ℓ i k X^2/16).trans_le hf.1
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_le_pow_left₀ (by positivity) hf.1 2]

theorem ratio_clipped (hl : 0 < ℓ) (hr : 0 < r) (hd : r ≤ δ) (i k : Fin N) (X : Torus N) :
    min 1 (r^4 * repel ℓ 0 i k X) ≤
      256 * (r^2 * spectatorKernel ℓ δ (relativeSite i k X)) := by
  let s := sep ℓ i k X
  have hn : 0 ≤ s := sep_nn hl _ _ _
  have hh := mul_le_mul_of_nonneg_left (repel_zero_le hl i k X) (pow_nonneg hr.le 4)
  have hm := spectatorKernel_nn ℓ δ (relativeSite i k X)
  rcases hn.eq_or_lt with hs|hs
  · change 0 = sep ℓ i k X at hs
    rw [← hs] at hh
    norm_num at hh
    exact (min_le_right _ _).trans (hh.trans (by positivity))
  by_cases ht : s ≤ δ
  · have h₁ : s⁻¹^2 ≤ spectatorKernel ℓ δ (relativeSite i k X) := by
      refine le_add_of_le_of_nonneg ?_ (mul_nonneg (sq_nonneg _) (fourthTail_nn _ _ _))
      rw [ballKernel,ballPower,Set.indicator_of_mem (show siteRadius ℓ (relativeSite i k X) ∈
        Set.Ioc 0 δ from ⟨hs,ht⟩),pow_zero,one_div,inv_pow]
      exact le_rfl
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ (sq_nonneg r))
      (by norm_num))
    rcases le_total s r with hv|hv
    · refine (min_le_left _ _).trans ?_
      field_simp
      nlinarith [pow_le_pow_left₀ hs.le hv 2]
    refine (min_le_right _ _).trans (hh.trans ?_)
    change r^4 * (256 * (s^4)⁻¹) ≤ _
    field_simp
    nlinarith [pow_le_pow_left₀ hr.le hv 2]
  have hb := fourthTail_dom hl (hr.trans_le hd)
    (z := relativeSite i k X) (lt_of_not_ge ht)
  have hv : r^2 * (s^4)⁻¹ ≤ spectatorKernel ℓ δ (relativeSite i k X) :=
    le_add_of_nonneg_of_le (ballKernel_nn _ _ _ _) (mul_le_mul (pow_le_pow_left₀ hr.le hd 2) hb
      (by positivity) (by positivity))
  refine (min_le_right _ _).trans (hh.trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (sq_nonneg _)) (by norm_num))))
  unfold s
  exact le_of_eq (by ring)

def gatedForce (ℓ δ : ℝ) (i j : Fin N) (X : Torus N) :=
  if 1/2 ≤ isolation ℓ 0 i j X then ballKernel ℓ δ 0 (relativeSite i j X) else 0

end CoulombBEC
