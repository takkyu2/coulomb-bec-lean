module

public import CoulombBEC.LogComparison

/-!
# First moment of a singular moving potential under an arbitrary dominated bridge
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {ℓ s τ B C U : ℝ} {n : ℕ} {m : ℕ+} {y : Cell m.val}

def movingPrice (B τ C U : ℝ) :=
  (2*U + 8*pinFactor B τ + bridgeRate C ^ 2 * quadPrice B τ C) / bridgeRate C

theorem movingPrice_mono (B τ : ℝ) (hc : 0 < C) :
    Monotone (movingPrice B τ C) := by
  intro x y h
  have := bridgeRate_pos hc
  unfold movingPrice
  gcongr

theorem weighted_halves {G : Fin n → Cell m.val → ℝ} (hc : 0 < C) (hs : 0 < s)
    (hg : ∀ i a, 0 ≤ G i a) {q : (Fin (n+1) → Cell m.val) → ℝ} (hq : ∀ x, 0 ≤ q x) :
    bridgeRate C * (𝔼 x, q x * ∑ i, s * sampledValue G x i) ≤
      (𝔼 x, q x * log (tubeProduct C s G false x)) +
      (𝔼 x, q x * log (tubeProduct C s G true x)) +
      bridgeRate C ^ 2 * (𝔼 x, q x * ∑ i, (s * sampledValue G x i)^2) := by
  rw [mul_expect,mul_expect,← expect_add_distrib,← expect_add_distrib]
  refine expect_le_expect fun x _ ↦ ?_
  rw [mul_left_comm (bridgeRate C),mul_left_comm (bridgeRate C ^ 2),← mul_add,← mul_add]
  exact mul_le_mul_of_nonneg_left (halves_log hc hs hg x) (hq x)

theorem Resolved.moving_bound (h : Resolved ℓ s m (n+1)) (hl : 1 ≤ ℓ) (hs : 0 < s)
    (ht : ((n+1:ℕ):ℝ)*s = τ) (hτ : 0 < τ) (hu : τ ≤ 1)
    (hy : siteRadius ℓ (meshSite y) ≤ B/128) (hc : 0 < C) {G : Fin n → Cell m.val → ℝ}
    (hn : ∀ i a, 0 ≤ G i a) (hg : ∀ i, SpatialBound ℓ C (G i))
    {q : (Fin (n+1) → Cell m.val) → ℝ} (hq : ∀ x, 0 ≤ q x)
    (hm : (𝔼 x, q x) = walkHeat ℓ s m (n+1) y)
    (hb : ∀ x, q x ≤ exp U * pinnedWeight ℓ s y x) (hv : exp U * sliceRoot s ≤ 1) :
    (𝔼 x, q x * ∑ i, s * sampledValue G x i) ≤ movingPrice B τ C U * walkHeat ℓ s m (n+1) y := by
  have hr := bridgeRate_pos hc
  have hpos (d x) : 0 < tubeProduct C s G d x := prod_pos fun _ _ ↦
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (mul_pos hr hs).le (hn _ _))
  have ht' (d) := integral_log_le hq hb (hpos d)
    (h.product_average hl hs ht hτ hu hy hc hn hg d)
  have hx := integral_cap_le hb
    (H:=fun x ↦ ∑ i, (s * sampledValue G x i)^2) (fun _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)
    (h.pin_quadratic hl hs ht hτ hu hy hg)
  have hp := walkHeat_nn (zero_lt_one.trans_le hl) hs m (n+1) y
  have hh := mul_le_mul_of_nonneg_right hv (mul_nonneg (quadPrice_nn B τ C) hp)
  have hz := weighted_halves hc hs hn hq
  have hw := add_le_add (add_le_add (ht' false) (ht' true))
    (mul_le_mul_of_nonneg_left hx (sq_nonneg (bridgeRate C)))
  rw [hm] at hw
  apply le_of_mul_le_mul_left _ hr
  rw [movingPrice,← mul_assoc,mul_div_cancel₀ _ hr.ne']
  linarith only [hz,hw,mul_le_mul_of_nonneg_left hh (sq_nonneg (bridgeRate C))]

end CoulombBEC
