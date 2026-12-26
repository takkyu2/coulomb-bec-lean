module

public import CoulombBEC.CloseTransfers
public import CoulombBEC.ShortPotential
public import CoulombBEC.ResolvedRate

/-!
# Exact separation of the short potential in the density response
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {b : Box} {ψ z : Amp b.N} {S : Set (Amp b.N)} {p : Wave} {P : ℝ}

theorem long_stress_eq {N : ℕ} (ℓ : ℝ) (p : Wave) (u : Amp N) :
    longitudinalStress ℓ p u = stressOperator ℓ p u := by
  ext x
  simp only [Nat.cast_ofNat,longitudinalStress,stressOperator,Finset.sum_apply,stressBlock,longitudinal_eq,move,
    sub_eq_add_neg]

theorem cap_eq (ℓ P : ℝ) (q : Wave) :
    min 1 (energy ℓ q / P^2) = 1 - forceTaper ℓ P q := by
  unfold forceTaper
  rcases le_total 1 (energy ℓ q / P^2) with h|h
  · rw [min_eq_left h,max_eq_left (sub_nonpos.mpr h),sub_zero]
  · rw [min_eq_right h,max_eq_right (sub_nonneg.mpr h),sub_sub_cancel]

theorem tapered_sum {F : Wave → ℝ} {a : ℝ} (hf : HasSum F a) (ℓ P : ℝ) :
    HasSum (fun q ↦ forceTaper ℓ P q * F q) (∑' q, forceTaper ℓ P q * F q) := by
  refine (hf.summable.norm.of_norm_bounded fun q ↦ ?_).hasSum
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (forceTaper_bounds _ _ _).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (forceTaper_bounds _ _ _).2

theorem collision_source_eq (hψ : Regular b.side ψ) (hz : Regular b.side z)
    (hP : 0 < P) (p : Wave) :
    collisionSource b P p ψ z = singularLine b P p ψ z := by
  have hr := transferBracket_sum hψ hz p
  have hf := forceForm_sum hψ hz.domain p
  have hs := ((hr.sub (tapered_sum hr b.side P)).mul_left 4).add
    ((hf.sub (tapered_sum hf b.side P)).mul_left (gap b ψ z))
  rw [tapered_bracket hψ hz hP p,tapered_product hψ.domain hz.domain hP p] at hs
  rw [singularLine,densityForce_eq b hP,← hs.tsum_eq]
  refine tsum_congr fun q ↦ ?_
  simp only [Nat.cast_ofNat,cap_eq,long_stress_eq,transferBracket,forceProduct]
  ring

theorem collision_bound (h : Ground b ψ) (hc : Complete b S) (hl : 1 ≤ b.side)
    (hp : p ≠ 0) (hP : 1 ≤ P) (hd : P^11 ≤ b.density) (hu : energy b.side p ≤ P^2) :
    Summable (fun i : S ↦ collisionTerm b P p ψ i.val) ∧
    spread b ψ p S ≤ 4 * collisionSum b P p ψ S / (b.N * energy b.side p) +
      coreConstant / P^4 := by
  have ht := energy_pos b.side_pos hp
  have hn := b.num_pos
  have he := peak_pos b.side p
  have hh (i : S) : collisionTerm b P p ψ i.val = singularTerm b P p ψ i.val := by
    rw [collisionTerm,singularTerm,collision_source_eq h.eigen.regular (hc.1.eigen i).regular
      (zero_lt_one.trans_le hP)]
  simp only [collisionSum,hh]
  obtain ⟨ha,hb⟩ := singular_bound h hc hl hp hP hd hu
  refine ⟨ha, (spread_residual h hc hl hp hP hd hu).2.trans ?_⟩
  have hv := mul_le_mul_of_nonneg_left (resolved_rate h hl hP hd hu)
    (sq_nonneg (peak b.side p)⁻¹)
  have hw : (peak b.side p)⁻¹^2 * resolvedCost b P p ψ ≤
      b.N * energy b.side p * (resolvedConstant/P^4) := hv.trans_eq (by field_simp)
  apply (mul_le_mul_iff_right₀ (mul_pos hn ht)).mp
  rw [mul_add,mul_div_cancel₀ _ (mul_pos hn ht).ne',mul_add _ (_/_),
    mul_div_cancel₀ _ (mul_pos hn ht).ne']
  change _ ≤ 4 * singularSum b P p ψ S + _
  rw [show coreConstant = 4*resolvedConstant + 2*forceConstant from by
    unfold coreConstant resolvedConstant
    push_cast
    ring]
  linear_combination 2*hb + 4*hw

end CoulombBEC
