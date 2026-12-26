module

public import CoulombBEC.Definitions

/-!
# Summable total slope at geometric scales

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

def span (k : ℕ) := 8^k
def width (k : ℕ) := 4^k

theorem dims (k : ℕ) : 0 < width k ∧ width k ≤ span k ∧ k ≤ span k := by
  unfold width span
  exact ⟨by positivity, Nat.pow_le_pow_left (by decide) k,
    (Nat.lt_two_pow_self (n := k)).le.trans (Nat.pow_le_pow_left (by decide) k)⟩

theorem span_pos (k : ℕ) : 0 < span k := (dims k).1.trans_le (dims k).2.1

instance widthNZ (k : ℕ) : NeZero (width k) := ⟨(dims k).1.ne'⟩

def maxSpeed (k : ℕ) := ((width k : ℝ)-1) / (2*(span k:ℝ))

theorem maxSpeed_nn (k : ℕ) : 0 ≤ maxSpeed k :=
  div_nonneg (sub_nonneg.mpr (by exact_mod_cast (dims k).1)) (by positivity)

theorem cumulative (d : ℕ) : ∑ k ∈ range d, maxSpeed k ≤ 1 := by
  apply le_trans (b := ∑ k ∈ range d, 1/2 * (1/2:ℝ)^k)
  · apply sum_le_sum
    intro k _
    rw [maxSpeed,width,span]
    push_cast
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2*8^k),
      show (1/2:ℝ)*(1/2)^k*(2*8^k) = (1/2:ℝ)^k*8^k by ring,← mul_pow]
    norm_num
  · rw [← mul_sum,geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1),
      show (1/2:ℝ)-1 = -(1/2) by norm_num,div_neg]
    linarith [show 0 ≤ (1/2:ℝ)^d by positivity]

end Sway

end CoulombBEC
