module

public import CoulombBEC.TileRates

/-!
# Summing over scales including the logarithmic loss

Adapted from https://github.com/takkyu2/cubic-bose-hubbard-bec-lean
(BH/ChoicesOfPaths.lean, commit 7a1e0cbc6633c42036516b65c4211b0ca1f0aad2,
blob 39189a8a4f819821d2c433f6269b2048c65e4f12; Apache License 2.0, see LICENSE).
Modified for square inverse distance on the periodic continuum grid.
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Sway

variable {a b : ℝ}

def tailCost (b : ℝ) (k : ℕ) := 28*b*((k:ℝ)+2)*(1/2:ℝ)^k

theorem interval_bound (k : ℕ) :
    interval a b k ≤ tailCost b k - tailCost b (k+1) := by
  rw [interval,span,span,width]
  push_cast
  rw [pow_succ]
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by
    linarith [show (0:ℝ) ≤ 8^k by positivity])).trans (le_of_eq ?_)
  rw [show (2*(8^k*8)-2*8^k) * (b*((k:ℝ)+1)/(4^k)^2) =
    14*b*((k:ℝ)+1) * (8^k / (4^k)^2) by ring,← pow_mul,mul_comm k,pow_mul,← div_pow]
  unfold tailCost
  rw [show (8:ℝ) / 4^2 = 1/2 by norm_num,pow_succ,Nat.cast_succ]
  ring

theorem total_rate (ha : 0 ≤ a) (hb : 0 ≤ b) (d : ℕ) :
    ∑ i ∈ range d, rate a b i ≤ 2*a + 56*b := by
  have hh := horizon ha hb d
  have hs := (dims d).2.2
  apply (sum_le_sum_of_subset_of_nonneg (range_mono (show d ≤ 2*span d by omega))
    (fun i _ _ => rate_nn ha hb i)).trans
  apply hh.trans
  apply add_le_add le_rfl
  apply (sum_le_sum (fun k _ => interval_bound k)).trans
  rw [sum_range_sub']
  have h : 0 ≤ tailCost b d := by unfold tailCost; positivity
  apply (sub_le_self _ h).trans_eq
  simp [tailCost]
  ring

theorem summable_rate (ha : 0 ≤ a) (hb : 0 ≤ b) : Summable (rate a b) :=
  summable_of_sum_range_le (rate_nn ha hb) (total_rate ha hb)

end Sway

end CoulombBEC
