module

public import CoulombBEC.EndpointSlice

/-!
# Linear and quadratic local time errors for spatially square-integrable functions
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {ℓ s τ B C : ℝ} {m : ℕ+} {n T : ℕ} {y : Cell m.val}

theorem Resolved.slice_square (h : Resolved ℓ s m T) (hl : 1 ≤ ℓ) (hs : 0 < s)
    (ht : T*s ≤ 1) {k : ℕ} (hk : 0 < k) (hn : k ≤ T)
    {G : Cell m.val → ℝ} (hg : SpatialBound ℓ C G) :
    (𝔼 a, walkHeat ℓ s m k a * G a ^ 2) ≤
      2*heatHeight*C^2 / (sliceRoot (k*s)^3)^2 := by
  have hp : 0 < (k:ℝ)*s := by positivity
  have hu := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hs.le).trans ht
  have hx (a) : walkHeat ℓ s m k a * G a ^ 2 ≤
      2 * (heatHeight * ℓ^3 / (√(k*s))^3) * G a ^ 2 :=
    mul_le_mul_of_nonneg_right (((h.step _ hk hn).high a).trans
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
        (siteHeat_bound hl hp hu _)) zero_le_two)) (sq_nonneg _)
  refine (expect_le_expect (s:=univ) fun a _ ↦ hx a).trans ?_
  rw [← mul_expect,← pow_mul,mul_comm 3 2,pow_mul,slice_sq]
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hg (mul_pos zero_lt_two heat_height_pos).le) (by positivity))
  exact le_of_eq (by ring)

theorem Resolved.pin_first (h : Resolved ℓ s m (n+1)) (hl : 1 ≤ ℓ) (hs : 0 < s)
    (ht : ((n+1:ℕ):ℝ)*s = τ) (hτ : 0 < τ) (hu : τ ≤ 1) (hy : siteRadius ℓ (meshSite y) ≤ B/128)
    {G : Cell m.val → ℝ} (hn : ∀ a, 0 ≤ G a) (hc : 0 ≤ C) (hg : SpatialBound ℓ C G)
    (i : Fin n) :
    (𝔼 x, pinnedWeight ℓ s y x * (s * G (originTrack x i.castSucc.succ))) ≤
      timeSlice s i * walkGain * C * (pinFactor B τ * walkHeat ℓ s m (n+1) y) := by
  obtain ⟨d,k,hk,he,hb⟩ := split_time hs i
  have h₁ := h.test_section hl hs ht hτ hu hy hn hk d
  rw [he] at h₁
  have h₂ := h.smooth hl hs (ht.le.trans hu) (Nat.succ_pos k.val)
    (show k.val+1 ≤ n+1 by omega) hc (hg.orient d y)
  have hq := mul_nonneg (pinFactor_pos B τ).le (walkHeat_nn (zero_lt_one.trans_le hl) hs m (n+1) y)
  simp_rw [mul_left_comm (pinnedWeight ℓ s y _) s,← mul_expect]
  refine (mul_le_mul_of_nonneg_left h₁ hs.le).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hq
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h₂) hs.le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hb walkGain_pos.le) hc)
  unfold bridgeSlice
  exact le_of_eq (by ring)

end CoulombBEC
