module

public import CoulombBEC.LocalObservables
public import CoulombBEC.ShortRate

/-!
# A volume-free comparison expressed only in the primitive box and physical coordinates
-/

@[expose] public section
noncomputable section
open Finset Real MeasureTheory Filter Topology

namespace CoulombBEC

open scoped ContDiff

variable {ℓ R : ℝ} {b : Box} {ψ z : Amp b.N}

theorem radialWeight_eq (hl : 0 < ℓ) (hr : 0 < R) (hs : R < ℓ/2) (q : Wave) :
    radialWeight unitCore ℓ R q = shortCoefficient ℓ R q := by
  by_cases hq : q = 0
  · simp [hq,radialWeight,shortCoefficient_eq hl hr hs]
  have h := core_wave hl hr hs q
  have hi : Integrable (fun y : Site ↦ waveFn (-q) y * ((∫ t, siteCore ℓ R t : ℝ) : ℂ)) volume :=
    (integrable_const _).bdd_mul (waveFn (-q)).continuous.aestronglyMeasurable
      (c := 1) (Eventually.of_forall fun y ↦ (wave_norm _ y).le)
  rw [shortCoefficient]
  simp only [centeredCore,Complex.ofReal_sub,mul_sub]
  rw [integral_sub (core_wave_int hl hr hs q) hi,integral_mul_const,wave_integral,
    ite_eq_right (neg_ne_zero.mpr hq),zero_mul,sub_zero,h,Complex.ofReal_re,
    mul_div_cancel₀ _ (pow_ne_zero _ hl.ne')]
  simp only [radialWeight,ite_eq_right hq,Nat.cast_ofNat,radTransform,PiLp.inner_apply,Real.inner_apply]
  rfl

theorem radialCost_eq (hr : 0 < R) (hs : R < b.side/2) (p : Wave) :
    radialCost unitCore b R p ψ z = radialTerm b R p ψ z := by
  simp only [radialCost,radialTerm,radialSource,radialTransfer,radialLine,
    Nat.cast_ofNat,radialWeight_eq b.side_pos hr hs,long_stress_eq,forceProduct]

theorem physical_residual :
    ∃ (χ : ℝ → ℝ) (A B : ℝ) (C : ℝ → ℝ → ℝ),
      ContDiff ℝ ∞ χ ∧ (∀ r, 0 ≤ χ r ∧ χ r ≤ 1) ∧ (∀ r, |r| ≤ 1/2 → χ r = 1) ∧
      (∀ r, 1 ≤ |r| → χ r = 0) ∧ 0 < A ∧ 0 ≤ B ∧ (∀ R M, 0 < C R M) ∧
      ∀ (b : Box) (ψ : Amp b.N) (S : Set (Amp b.N)) (p : Wave) (R P M : ℝ),
        Ground b ψ → Complete b S → 1 ≤ b.side → p ≠ 0 → 0 < R → R < b.side/2 →
        1 ≤ P → P^11 ≤ b.density → energy b.side p ≤ M → M ≤ P^2 →
        Summable (fun i : S ↦ radialCost χ b R p ψ i.val) ∧
        spread b ψ p S ≤ 4 * ((∑' i : S, radialCost χ b R p ψ i.val) / (b.N * energy b.side p) +
          (A / P^4 + C R M / b.density + B * R^4)) := by
  refine ⟨unitCore,32 * (20*hessianConstant + staticConstant),2*coreError^2,
    fun R M ↦ (128 + 384 * (2*(1+M))^6) * smoothSize R * electricCost 2,
    unitCore_flat.smooth,fun r ↦ ⟨unitCore.nonneg,unitCore.le_one⟩,?_,?_,?_,by positivity,?_,?_⟩
  · intro r h
    exact unitCore.one_of_mem_closedBall (by rwa [Metric.mem_closedBall,dist_zero_right,
      Real.norm_eq_abs])
  · intro r h
    exact unitCore.zero_of_le_dist (by rwa [dist_zero_right,Real.norm_eq_abs])
  · have := hessianConstant_pos
    have := staticConstant_pos
    positivity
  · intro R M
    have := smoothSize_pos R
    have := electricCost_pos (by norm_num : (0:ℝ) < 2)
    positivity
  · intro b ψ S p R P M h hc hl hp hr hs hP hd hu hm
    simp only [radialCost_eq hr hs,mul_right_comm (2:ℝ) (coreError^2) (R^4)]
    exact radial_bound h hc hl hp hr hs hP hd hu hm

end CoulombBEC
