module

public import CoulombBEC.RegularPowers

/-!
# Cost of raising the momentum cutoff in proportion to the cube root of the frequency
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

namespace Zoom

variable {κ : ℝ}

/-- If the frequency grows by κ⁶, the cutoff grows by κ². The cost grows by at
most κ¹⁰. The square of the lower edge then leaves a summable factor κ⁻². -/
theorem block_cost (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Probe) (κ : ℝ), 1 ≤ κ →
      totalTerm x.d R (x.s*(x.v*κ^2)) x.s x.t κ ≤ C / x.s^2 * x.v^5 * κ^10 := by
  obtain ⟨A,hA,ha⟩ := fixed_scale R
  obtain ⟨B,hB,hb⟩ := motion_scale R
  refine ⟨4*(A+4*2^24*B)+1,by positivity,fun x κ hk ↦ ?_⟩
  have hs := x.sp
  have hv := x.vp
  have hκ := zero_lt_one.trans_le hk
  have hk' : x.v ≤ x.v * κ^2 := le_mul_of_one_le_right hv.le (one_le_pow₀ hk)
  let y : Probe := ⟨x.d,x.s,x.v*κ^2,x.t,x.hs,x.hv.trans hk',x.hd,x.ht,
    x.band.trans (pow_le_pow_left₀ hv.le hk' _)⟩
  have h₁ : fixedTerm x.d R (x.s*(x.v*κ^2)) x.s x.t ≤ A / x.s^2 * x.v^5 * κ^10 := by
    refine ((le_abs_self _).trans (ha y)).trans_eq ?_
    dsimp only [y]
    rw [show (-2:ℤ) = -↑(2:ℕ) by decide,show (5:ℤ) = ↑(5:ℕ) by decide,zpow_neg,zpow_natCast,zpow_natCast]
    ring
  have h₂ : (1+x.t^2)^2 * (2*κ)^24 * rareCost x.d (R/(x.s*(x.v*κ^2))) 1 ≤
      4*2^24*B / x.s^2 * x.v^5 * κ^10 := by
    have he : 1+x.t^2 ≤ 2*x.v^4 := by
      have ht := pow_le_pow_left₀ x.ht x.band 2
      nlinarith only [ht,one_le_pow₀ x.hv (n:=4)]
    refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hb y))
      (by positivity : 0 ≤ (1+x.t^2)^2 * (2*κ)^24)).trans ?_
    dsimp only [y]
    rw [show (-2:ℤ) = -↑(2:ℕ) by decide,show (-7:ℤ) = -↑(7:ℕ) by decide,
      zpow_neg,zpow_neg,zpow_natCast,zpow_natCast]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (by positivity) he 2) (by positivity : 0 ≤ (2*κ)^24)) (by positivity)).trans ?_
    refine le_trans (b := 4*2^24*B / x.s^2 * x.v * κ^10) (le_of_eq ?_) (by
      gcongr
      exact le_self_pow₀ x.hv (by decide))
    field_simp
    ring
  rw [totalTerm]
  have h₃ : 0 ≤ 1/x.s^2 * x.v^5 * κ^10 := by positivity
  linear_combination 4 * h₁ + 4 * h₂ + h₃

end Zoom

end CoulombBEC
