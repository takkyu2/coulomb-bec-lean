module

public import CoulombBEC.WalkQuality
public import CoulombBEC.BlockExponent
public import CoulombBEC.SiteHeatLower

/-!
# Uniform cost of fixing the endpoint of a short free path
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {ℓ t τ B s : ℝ} {T : ℕ} {m : ℕ+}

def heatBase := (√(4*π))^3
def bridgePrice := 32 * heatHeight * heatBase

theorem heatBase_pos : 0 < heatBase := by unfold heatBase; positivity

theorem bridgePrice_pos : 0 < bridgePrice := by
  have := heat_height_pos
  have := heatBase_pos
  unfold bridgePrice
  positivity

theorem heat_peak (hl : 1 ≤ ℓ) (ht : 0 < t) (hu : t ≤ 1) (hτ : 0 < τ) (hv : τ ≤ 2*t) (x : Site) :
    siteHeat ℓ t x * (√τ)^3 ≤ 8 * heatHeight * ℓ^3 := by
  have hh := (le_abs_self _).trans (siteHeat_bound hl ht hu x)
  have ha : √τ ≤ 2*√t := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt ht.le]
    rw [sq_sqrt hτ.le]
    linarith only [hv,ht]
  have ha' := pow_le_pow_left₀ (sqrt_nonneg _) ha 3
  rw [mul_pow] at ha'
  rw [le_div_iff₀ (by positivity)] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left ha' (siteHeat_pos (zero_lt_one.trans_le hl) ht x).le]

theorem pinned_floor (hl : 0 < ℓ) (hτ : 0 < τ) {z : Site}
    (hz : siteRadius ℓ z ≤ B/128) :
    ℓ^3 ≤ exp (pinPrice B τ) * heatBase * (√τ)^3 * siteHeat ℓ τ z := by
  have he : -pinPrice B τ ≤ -(4*τ)⁻¹ * siteRadius ℓ z ^ 2 := by
    have hu := pow_le_pow_left₀ (radius_nn hl z) hz 2
    rw [pinPrice]
    field_simp
    linarith only [hu]
  have h := (exp_le_exp.mpr he).trans (siteHeat_lower hl hτ z)
  rw [exp_neg] at h
  have hh := mul_le_mul_of_nonneg_left h (mul_pos (pow_pos hl 3) (exp_pos (pinPrice B τ))).le
  rw [heatMass] at hh
  unfold heatBase
  field_simp at hh
  linarith only [hh]

theorem Resolved.pin (h : Resolved ℓ s m T) (hl : 1 ≤ ℓ) (hs : 0 < s)
    (ht : T*s = τ) (hτ : 0 < τ) (hu : τ ≤ 1) {y : Cell m.val} (hz : siteRadius ℓ (meshSite y) ≤ B/128)
    {k : ℕ} (hk : k ≤ T) (hk' : T ≤ 2*k) (a : Cell m.val) :
    walkHeat ℓ s m k a ≤ bridgePrice * exp (pinPrice B τ) * walkHeat ℓ s m T y := by
  have hp : 0 < T := by by_contra! hf; simp [Nat.eq_zero_of_le_zero hf] at ht; linarith
  have hv : 0 < k := by omega
  have hl' := zero_lt_one.trans_le hl
  have hh := (h.step T hp le_rfl).low y
  rw [ht] at hh
  have hi := heat_peak hl (show 0 < (k:ℝ)*s by positivity)
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hs.le).trans (ht.le.trans hu)) hτ
    (by rw [← ht,← mul_assoc]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk') hs.le)
    (meshSite a)
  have h₁ := mul_le_mul_of_nonneg_right ((h.step k hv hk).high a)
    (show 0 ≤ (√τ)^3 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (pinned_floor hl' hτ hz) heat_height_pos.le
  have h₃ := mul_le_mul_of_nonneg_left hh (show 0 ≤
    exp (pinPrice B τ) * heatHeight * heatBase * (√τ)^3 by
      have := heat_height_pos; have := heatBase_pos; positivity)
  apply le_of_mul_le_mul_right _ (show 0 < (√τ)^3 by positivity)
  unfold bridgePrice
  linarith only [hi,h₁,h₂,h₃]

end CoulombBEC
