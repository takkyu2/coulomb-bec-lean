module

public import CoulombBEC.SliceMoments

/-!
# Vanishing second-order cost, with time scale fixed before core removal
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {ℓ s τ B C : ℝ} {m : ℕ+} {n : ℕ} {y : Cell m.val}

theorem Resolved.pin_second (h : Resolved ℓ s m (n+1)) (hl : 1 ≤ ℓ) (hs : 0 < s)
    (ht : ((n+1:ℕ):ℝ)*s = τ) (hτ : 0 < τ) (hu : τ ≤ 1) (hy : siteRadius ℓ (meshSite y) ≤ B/128)
    {G : Cell m.val → ℝ} (hg : SpatialBound ℓ C G) (i : Fin n) :
    (𝔼 x, pinnedWeight ℓ s y x * (s * G (originTrack x i.castSucc.succ))^2) ≤
      timeSlice s i * sliceRoot s * (2*heatHeight*C^2) *
        (pinFactor B τ * walkHeat ℓ s m (n+1) y) := by
  obtain ⟨d,k,hk,he,hb⟩ := split_time hs i
  have h₁ := h.test_section hl hs ht hτ hu hy (G:=fun a ↦ G a^2) (fun a ↦ sq_nonneg _) hk d
  rw [he] at h₁
  have h₂ := h.slice_square hl hs (ht.le.trans hu) (Nat.succ_pos k.val)
    (show k.val+1 ≤ n+1 by omega) (hg.orient d y)
  have hq := mul_nonneg (pinFactor_pos B τ).le (walkHeat_nn (zero_lt_one.trans_le hl) hs m (n+1) y)
  simp_rw [mul_pow,mul_left_comm (pinnedWeight ℓ s y _) (s^2),← mul_expect]
  refine (mul_le_mul_of_nonneg_left h₁ (sq_nonneg s)).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hq
  refine (mul_le_mul_of_nonneg_left h₂ (sq_nonneg s)).trans ?_
  have hp := mul_le_mul hb (bridgeSlice_small hs k) (bridgeSlice_nn hs _) (timeSlice_nn hs _)
  have hh : 0 ≤ 2*heatHeight*C^2 := mul_nonneg (mul_pos zero_lt_two heat_height_pos).le (sq_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hp hh)
  unfold bridgeSlice
  exact le_of_eq (by ring)

def quadPrice (B τ C : ℝ) := 8 * (2*heatHeight*C^2) * pinFactor B τ

theorem quadPrice_nn (B τ C : ℝ) : 0 ≤ quadPrice B τ C := by
  have := heat_height_pos
  have := pinFactor_pos B τ
  unfold quadPrice
  positivity

theorem Resolved.pin_quadratic (h : Resolved ℓ s m (n+1)) (hl : 1 ≤ ℓ) (hs : 0 < s)
    (ht : ((n+1:ℕ):ℝ)*s = τ) (hτ : 0 < τ) (hu : τ ≤ 1) (hy : siteRadius ℓ (meshSite y) ≤ B/128)
    {G : Fin n → Cell m.val → ℝ} (hg : ∀ i, SpatialBound ℓ C (G i)) :
    (𝔼 x, pinnedWeight ℓ s y x * ∑ i, (s * sampledValue G x i)^2) ≤
      sliceRoot s * quadPrice B τ C * walkHeat ℓ s m (n+1) y := by
  have hp := walkHeat_nn (zero_lt_one.trans_le hl) hs m (n+1) y
  have hq := pinFactor_pos B τ
  have hh := heat_height_pos
  have hr := sliceRoot_pos hs
  simp only [mul_sum,avg_sum,sampledValue]
  refine (sum_le_sum fun i _ ↦ h.pin_second hl hs ht hτ hu hy (hg i) i).trans ?_
  rw [← sum_mul,← sum_mul,← sum_mul]
  refine le_trans (b:=8 * sliceRoot s * (2*heatHeight*C^2) *
    (pinFactor B τ * walkHeat ℓ s m (n+1) y)) ?_ (by unfold quadPrice; exact le_of_eq (by ring))
  have hx := timeSlice_total hs (ht.le.trans hu)
  gcongr

end CoulombBEC
