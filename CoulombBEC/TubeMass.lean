module

public import CoulombBEC.UnpinnedTail
public import CoulombBEC.PinnedTail

/-!
# Uniform mass retained by the tube tests before and after conditioning
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {ℓ s τ B L : ℝ} {m : ℕ+} {D T : ℕ}

def tubeRate := 160 + 40 * bridgePrice
def tubeTime := (131072*tubeRate)⁻¹

theorem tubeRate_large : 160 ≤ tubeRate := by
  unfold tubeRate
  linarith only [bridgePrice_pos]

theorem tubeTime_pos : 0 < tubeTime := by
  have : 0 < tubeRate := by linarith only [tubeRate_large]
  unfold tubeTime
  positivity

theorem tube_time {τ : ℝ} (h : τ ≤ tubeTime) : 131072*tubeRate*τ ≤ 1 := by
  have : 0 < tubeRate := by linarith only [tubeRate_large]
  rw [tubeTime,← one_div,le_div_iff₀ (by positivity),mul_comm] at h
  exact h

theorem tube_free (hl : 0 < ℓ) (hs : 0 < s) (h : T = 2^D) (ht : T*s = τ)
    (hτ : 0 < τ) (hb : 1 ≤ B) (hu : τ ≤ tubeTime) (ha : Resolved ℓ s m T) :
    (𝔼 x : Fin T → Cell m.val, freeTrack ℓ s m x)/2 ≤
      𝔼 x, freeTrack ℓ s m x * flag (inTube ℓ B h x) := by
  have hm := expect_le_expect (s:=univ) fun x : Fin T → Cell m.val ↦
    fun _ ↦ mul_le_mul_of_nonneg_left (tube_sieve ℓ B h x) (freeTrack_pos hl hs m x).le
  simp only [mul_sub,mul_one,expect_sub_distrib,mul_sum] at hm
  rw [avg_sum] at hm
  have hh := hm.trans (sum_le_sum fun e _ ↦ free_jump hl hs h ht hτ hb (tube_time hu) e ha)
  rw [← mul_sum] at hh
  have hk := clock_penalty (show 3 ≤ tubeRate by linarith only [tubeRate_large]) D
  have he : 40 * exp (-tubeRate) ≤ 1/4 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    linarith only [add_one_le_exp tubeRate,tubeRate_large]
  have hp : 1/2 ≤ 𝔼 x : Fin T → Cell m.val, freeTrack ℓ s m x := by
    rw [freeTrack_mass]; exact ha.big
  linarith only [hh,hk,he,hp]

theorem tube_pinned (hl : 1 ≤ ℓ) (hs : 0 < s) (h : T = 2^D) (ht : T*s = τ)
    (hτ : 0 < τ) (ht' : τ ≤ 1) (hb : 1 ≤ B) (hu : τ ≤ tubeTime)
    (ha : Resolved ℓ s m T) {y : Cell m.val} (hy : siteRadius ℓ (meshSite y) ≤ B/128) :
    walkHeat ℓ s m T y / 2 ≤
      𝔼 x : Fin T → Cell m.val, freeTrack ℓ s m x *
        (flag (inTube ℓ B h x) * atom (y - -originTrack x 0)) := by
  have hl' := zero_lt_one.trans_le hl
  have hm := expect_le_expect (s:=univ) fun x : Fin T → Cell m.val ↦ fun _ ↦
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (tube_sieve ℓ B h x)
      (atom_nn (y - -originTrack x 0))) (freeTrack_pos hl' hs m x).le
  simp only [sub_mul,mul_sub,one_mul,expect_sub_distrib,sum_mul,mul_sum] at hm
  rw [avg_sum,track_end] at hm
  have hh := hm.trans (sum_le_sum fun e _ ↦ pinned_jump hl hs h ht hτ ht' hb (tube_time hu) e ha hy)
  rw [← sum_mul,← sum_mul,← mul_sum] at hh
  have hk := clock_penalty (show 3 ≤ tubeRate by linarith only [tubeRate_large]) D
  have he : 20 * exp (-tubeRate) * bridgePrice ≤ 1/2 := by
    rw [mul_right_comm,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    have := add_one_le_exp tubeRate
    unfold tubeRate at *
    linarith only [this]
  have hx : (10 * ∑ e : ClockBlock D, exp (-(tubeRate * (e.level+1)))) * bridgePrice ≤ 1/2 := by
    linarith only [mul_le_mul_of_nonneg_right hk bridgePrice_pos.le,he]
  linarith only [hh,mul_le_mul_of_nonneg_right hx (walkHeat_nn hl' hs m T y)]

end CoulombBEC
